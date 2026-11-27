use std::ops::{Index, IndexMut};

use crate::syntax::{span::Span, symbol::Symbol};

/// Flat storage for one parsed source file. Node IDs index into these
/// vectors; node counts are bounded by the token count, which is bounded by
/// the `u32` source size limit enforced by the lexer.
#[derive(Debug, Default)]
pub struct Ast {
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub stmts: Vec<Stmt>,
    pub items: Vec<Item>,
    /// Top-level items of the file, in source order.
    pub root: Vec<ItemId>,
}

macro_rules! arena_id {
    ($id:ident, $node:ty, $field:ident, $alloc:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $id(u32);

        impl $id {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }

        impl Index<$id> for Ast {
            type Output = $node;

            fn index(&self, id: $id) -> &$node {
                &self.$field[id.index()]
            }
        }

        impl IndexMut<$id> for Ast {
            fn index_mut(&mut self, id: $id) -> &mut $node {
                &mut self.$field[id.index()]
            }
        }

        impl Ast {
            pub fn $alloc(&mut self, node: $node) -> $id {
                let id = $id(self.$field.len() as u32);
                self.$field.push(node);
                id
            }
        }
    };
}

arena_id!(ExprId, Expr, exprs, alloc_expr);
arena_id!(PatId, Pat, pats, alloc_pat);
arena_id!(StmtId, Stmt, stmts, alloc_stmt);
arena_id!(ItemId, Item, items, alloc_item);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ident {
    pub name: Symbol,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum LitKind {
    Int(u128),
    Float(f64),
    Str(Symbol),
    Char(char),
    Bool(bool),
    Null,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Lit {
    pub kind: LitKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// `-x`
    Neg,
    /// `not x`
    Not,
    /// `~x`
    BitNot,
    /// `&x` as a value; `&T` as a type.
    Ref,
    /// `&mut x` as a value; `&mut T` as a type.
    RefMut,
    /// `*p` as a value; owned pointer `*T` as a type.
    Star,
    /// `?T`; only meaningful on types.
    Optional,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    /// Operators that may be combined with `=` as compound assignment.
    pub fn is_compoundable(self) -> bool {
        matches!(
            self,
            BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Rem
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Shl
                | BinOp::Shr
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldName {
    Named(Ident),
    /// Positional access `t.0`.
    Index {
        index: u32,
        span: Span,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Option<ExprId>,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<StmtId>,
    pub tail: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub docs: Vec<Span>,
    pub vis: Visibility,
    pub name: Ident,
    pub ty: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Lit(Lit),
    Name(Ident),
    SelfValue,
    SelfType,
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Assign {
        op: Option<BinOp>,
        target: ExprId,
        value: ExprId,
    },
    Is {
        subject: ExprId,
        constraint: ExprId,
    },
    Cast {
        expr: ExprId,
        ty: ExprId,
    },
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    Call {
        callee: ExprId,
        implicit_args: Vec<ExprId>,
        args: Vec<ExprId>,
    },
    MethodCall {
        receiver: ExprId,
        method: Ident,
        implicit_args: Vec<ExprId>,
        args: Vec<ExprId>,
        optional: bool,
    },
    Field {
        base: ExprId,
        name: FieldName,
        optional: bool,
    },
    Path {
        base: ExprId,
        name: Ident,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },

    StructLit {
        ty: Option<ExprId>,
        fields: Vec<FieldInit>,
    },
    InferredVariant(Ident),
    Array(Vec<ExprId>),
    ArrayRepeat {
        value: ExprId,
        count: ExprId,
    },
    Block(Block),
    Comptime(Block),
    If {
        comptime: bool,
        cond: ExprId,
        then: Block,
        else_: Option<ExprId>,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
    },
    While {
        cond: ExprId,
        body: Block,
    },
    For {
        pat: PatId,
        iter: ExprId,
        body: Block,
    },
    Loop {
        body: Block,
    },
    Break(Option<ExprId>),
    Continue,
    Return(Option<ExprId>),
    TypeBound(Vec<ExprId>),
    FnType {
        params: Vec<ExprId>,
        ret: Option<ExprId>,
    },
    StructType(Vec<FieldDecl>),
    UnionType(Vec<FieldDecl>),
    EnumType {
        backing: Option<ExprId>,
        variants: Vec<EnumVariant>,
    },
    Error,
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub struct PatLit {
    pub lit: Lit,
    /// Set for `-1` and `-2.5`, folded into the pattern.
    pub negative: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldPat {
    pub name: Ident,
    /// `None` for shorthand `{ x }`, which binds `x`.
    pub pat: Option<PatId>,
    /// Shorthand `{ mut x }`.
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    /// `_`
    Wild,
    /// `x` or `mut x`
    Binding {
        name: Ident,
        mutable: bool,
    },
    Lit(PatLit),
    /// `a..=b` or `a..b`
    Range {
        start: PatLit,
        end: PatLit,
        inclusive: bool,
    },
    /// `Ty { fields }` or `.{ fields }`; `rest` for a trailing `..`.
    /// For unions, exactly one field and no `rest`.
    Struct {
        ty: Option<ExprId>,
        fields: Vec<FieldPat>,
        rest: bool,
    },
    /// `.Name`
    InferredVariant(Ident),
    /// A comptime constant used as a pattern, e.g. `Phase::Idle`.
    Const(ExprId),
    /// `a | b`
    Or(Vec<PatId>),
    Error,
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
    /// `let pat: ty = value;`
    Let {
        pat: PatId,
        ty: Option<ExprId>,
        value: Option<ExprId>,
    },
    /// An expression statement. `semi` is false only for block-like
    /// expressions (`if`, `match`, loops, blocks) written without `;`.
    Expr {
        expr: ExprId,
        semi: bool,
    },
    Item(ItemId),
}

// ---------------------------------------------------------------------------
// Items
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Visibility {
    Private,
    Pub,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SelfKind {
    /// `self` or `mut self`
    Value { mutable: bool },
    /// `&self`
    Ref,
    /// `&mut self`
    RefMut,
}

#[derive(Clone, Debug)]
pub enum ParamKind {
    SelfParam(SelfKind),
    Named {
        /// Explicit `comptime` marker. Parameters typed `type(...)` are
        /// comptime without it; that is decided in sema.
        comptime: bool,
        mutable: bool,
        name: Ident,
        /// `None` in an angle list (`<T>`), where the type defaults to `type`.
        ty: Option<ExprId>,
    },
}

#[derive(Clone, Debug)]
pub struct Param {
    pub kind: ParamKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub name: Ident,
    /// Inferred parameters from `<...>`.
    pub implicit_params: Vec<Param>,
    /// Parameters from `(...)`, comptime or runtime.
    pub params: Vec<Param>,
    pub ret: Option<ExprId>,
    pub where_clause: Vec<ExprId>,
    /// `None` for a signature without a body inside a trait.
    pub body: Option<Block>,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: Ident,
    /// Constructor parameters from `(...)`.
    pub params: Vec<Param>,
    pub where_clause: Vec<ExprId>,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug)]
pub struct EnumVariant {
    pub docs: Vec<Span>,
    pub name: Ident,
    /// Explicit discriminant `= expr`.
    pub value: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumDecl {
    pub name: Ident,
    /// Backing type from `enum(T)`. Defaults to `int` in sema.
    pub backing: Option<ExprId>,
    pub variants: Vec<EnumVariant>,
}

#[derive(Clone, Debug)]
pub struct TraitDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    /// Constraint after `is`, e.g. `trait Ord is Eq` or `is type(Eq, Hash)`.
    pub supertraits: Option<ExprId>,
    pub where_clause: Vec<ExprId>,
    /// Associated functions, types, and consts.
    pub items: Vec<ItemId>,
}

#[derive(Clone, Debug)]
pub struct AssocTypeDecl {
    pub name: Ident,
    /// `type Item is Eq;`
    pub bound: Option<ExprId>,
    /// `type Item = int;` in an impl, or a default in a trait.
    pub value: Option<ExprId>,
}

#[derive(Clone, Debug)]
pub struct ImplDecl {
    /// Parameters from `impl<...>`, solved by matching the head.
    pub implicit_params: Vec<Param>,
    /// `impl Trait for SelfTy`; `None` for an inherent impl.
    pub trait_ref: Option<ExprId>,
    pub self_ty: ExprId,
    pub where_clause: Vec<ExprId>,
    pub items: Vec<ItemId>,
}

#[derive(Clone, Debug)]
pub struct ConstDecl {
    pub name: Ident,
    pub ty: Option<ExprId>,
    /// `None` only for an associated const declared in a trait.
    pub value: Option<ExprId>,
}

#[derive(Clone, Debug)]
pub struct UseDecl {
    /// A `::` path expression naming the imported item.
    pub path: ExprId,
    /// `use a::b as c;`
    pub alias: Option<Ident>,
}

#[derive(Clone, Debug)]
pub struct ModDecl {
    pub name: Ident,
    /// Inline `mod m { ... }`; `None` for `mod m;` loaded from a file.
    pub items: Option<Vec<ItemId>>,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
    Fn(FnDecl),
    Struct(TypeDecl),
    Union(TypeDecl),
    Enum(EnumDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
    AssocType(AssocTypeDecl),
    Const(ConstDecl),
    Use(UseDecl),
    Mod(ModDecl),
    Error,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub kind: ItemKind,
    pub vis: Visibility,
    /// Spans of preceding `///` lines, including the `///` prefix.
    pub docs: Vec<Span>,
    pub span: Span,
}

impl Item {
    /// Declared name, if the item kind has one.
    pub fn name(&self) -> Option<Ident> {
        match &self.kind {
            ItemKind::Fn(decl) => Some(decl.name),
            ItemKind::Struct(decl) | ItemKind::Union(decl) => Some(decl.name),
            ItemKind::Enum(decl) => Some(decl.name),
            ItemKind::Trait(decl) => Some(decl.name),
            ItemKind::AssocType(decl) => Some(decl.name),
            ItemKind::Const(decl) => Some(decl.name),
            ItemKind::Mod(decl) => Some(decl.name),
            ItemKind::Use(decl) => decl.alias,
            ItemKind::Impl(_) | ItemKind::Error => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::symbol::Interner;

    #[test]
    fn arena_round_trip() {
        let mut interner = Interner::new();
        let mut ast = Ast::default();
        let name = Ident { name: interner.intern("x"), span: Span::new(0, 1) };
        let a = ast.alloc_expr(Expr { kind: ExprKind::Name(name), span: name.span });
        let b = ast.alloc_expr(Expr {
            kind: ExprKind::Lit(Lit { kind: LitKind::Int(1), span: Span::new(4, 5) }),
            span: Span::new(4, 5),
        });
        let sum = ast.alloc_expr(Expr {
            kind: ExprKind::Binary { op: BinOp::Add, lhs: a, rhs: b },
            span: Span::new(0, 5),
        });
        match &ast[sum].kind {
            ExprKind::Binary { op, lhs, rhs } => {
                assert_eq!(*op, BinOp::Add);
                assert_eq!(*lhs, a);
                assert_eq!(*rhs, b);
            }
            other => panic!("expected binary expression, got {other:?}"),
        }
        assert_eq!(ast.exprs.len(), 3);
    }
}
