//! The syntax tree of one source file, stored flat. Expressions, patterns,
//! statements and items each live in an arena on `Ast` and refer to each
//! other by id (`ExprId`, `PatId`, `StmtId`, `ItemId`). Types are ordinary
//! expressions, so there is no separate type tree. Names are interned
//! `Symbol`s and every node carries the `Span` it was parsed from.
//!
//! The parser builds this tree; name resolution and semantic analysis read
//! it through the arena indices and attach their results in side tables
//! keyed by the same ids.

use std::ops::{Index, IndexMut};

use super::{span::Span, symbol::Symbol};
pub use crate::list::List;
use crate::list::{ArenaMark, ListArena};

/// Flat storage for one parsed source file. Nodes refer to each other by ID;
/// node counts are bounded by the token count, which the lexer bounds by the
/// `u32` source size limit. A node's children are `List`s in `lists`, so
/// every node is `Copy` and owns no heap memory.
#[derive(Debug, Default)]
pub struct Ast {
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub stmts: Vec<Stmt>,
    pub items: Vec<Item>,
    pub lists: AstLists,
    /// Top-level items of the file, in source order.
    pub root: List<ItemId>,
}

/// Arena lengths at one point in time, used to discard nodes built by a
/// failed speculative parse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AstMark {
    exprs: usize,
    pats: usize,
    stmts: usize,
    items: usize,
    lists: ListsMark,
}

impl Ast {
    pub fn mark(&self) -> AstMark {
        AstMark {
            exprs: self.exprs.len(),
            pats: self.pats.len(),
            stmts: self.stmts.len(),
            items: self.items.len(),
            lists: self.lists.mark(),
        }
    }

    /// Drops every node and list built after `mark`.
    pub fn rewind(&mut self, mark: AstMark) {
        self.exprs.truncate(mark.exprs);
        self.pats.truncate(mark.pats);
        self.stmts.truncate(mark.stmts);
        self.items.truncate(mark.items);
        self.lists.truncate(mark.lists);
    }

    /// The elements of `list`.
    #[inline]
    pub fn list<T: AstListed>(&self, list: List<T>) -> &[T] {
        T::arena(&self.lists).get(list)
    }

    /// The elements of `list`, or none when there is no list.
    #[inline]
    pub fn list_or_empty<T: AstListed>(&self, list: Option<List<T>>) -> &[T] {
        list.map_or(&[], |list| self.list(list))
    }

    /// Where a new list of `T`s starts; see `ListArena::begin`.
    #[inline]
    pub fn begin<T: AstListed>(&self) -> usize {
        T::arena(&self.lists).begin()
    }

    /// Adds `value` to the list being built.
    #[inline]
    pub fn push<T: AstListed>(&mut self, value: T) {
        T::arena_mut(&mut self.lists).push(value);
    }

    /// The list of the values pushed since `at`.
    #[inline]
    pub fn finish<T: AstListed>(&mut self, at: usize) -> List<T> {
        T::arena_mut(&mut self.lists).finish(at)
    }

    /// A list holding `values`.
    pub fn alloc_list<T: AstListed>(&mut self, values: &[T]) -> List<T> {
        T::arena_mut(&mut self.lists).alloc(values)
    }
}

/// A type the AST keeps lists of, with the arena in `AstLists` that holds them.
pub trait AstListed: Copy {
    fn arena(lists: &AstLists) -> &ListArena<Self>;
    fn arena_mut(lists: &mut AstLists) -> &mut ListArena<Self>;
}

/// Declares `AstLists`, one `ListArena` per listed type, with its mark.
macro_rules! ast_lists {
    ($($ty:ty => $field:ident),* $(,)?) => {
        /// The arenas holding every child list of an `Ast`, one per type.
        #[derive(Debug, Default)]
        pub struct AstLists {
            $($field: ListArena<$ty>,)*
        }

        /// Where each of `AstLists`' arenas was at one moment.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct ListsMark {
            $($field: ArenaMark,)*
        }

        impl AstLists {
            fn mark(&self) -> ListsMark {
                ListsMark { $($field: self.$field.mark(),)* }
            }

            fn truncate(&mut self, mark: ListsMark) {
                $(self.$field.truncate(mark.$field);)*
            }
        }

        $(
            impl AstListed for $ty {
                #[inline]
                fn arena(lists: &AstLists) -> &ListArena<Self> {
                    &lists.$field
                }

                #[inline]
                fn arena_mut(lists: &mut AstLists) -> &mut ListArena<Self> {
                    &mut lists.$field
                }
            }
        )*
    };
}

ast_lists! {
    ExprId => exprs,
    PatId => pats,
    StmtId => stmts,
    ItemId => items,
    Span => spans,
    Ident => idents,
    FieldInit => field_inits,
    FieldPat => field_pats,
    MatchArm => arms,
    Param => params,
    FieldDecl => field_decls,
    Variant => variants,
    GenericParam => generics,
    TypeParam => type_params,
    Attr => attrs,
    AttrArg => attr_args,
    UseTree => use_trees,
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

        $crate::idx!($id);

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lit {
    Int(u64),
    /// The bits of an `f64`, so literals stay `Eq` and `Hash`.
    Float(u64),
    /// The string's value with escapes resolved.
    Str(Symbol),
    Char(char),
    Bool(bool),
    Null,
}

impl Lit {
    pub fn float(value: f64) -> Lit {
        Lit::Float(value.to_bits())
    }

    pub fn float_value(self) -> Option<f64> {
        match self {
            Lit::Float(bits) => Some(f64::from_bits(bits)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Visibility {
    /// Visible in the declaring module and the modules nested in it.
    Private,
    /// `pub(super)`: visible in the parent module and the modules nested
    /// in it.
    PubSuper,
    /// `pub(package)`: visible in the whole package.
    PubPackage,
    /// `pub`: visible wherever the parent module is.
    Pub,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// `-x`
    Neg,
    /// `~x`
    BitNot,
    /// `not x`
    Not,
    /// `*x`: a dereference.
    Deref,
    /// `*raw T`
    RawPtr,
    /// `?T`
    Optional,
    /// `&x` or `&T`
    Ref,
    /// `&mut x` or `&mut T`
    RefMut,
    /// `try x`
    Try,
    /// `comptime x`
    Comptime,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    /// `++`, array concatenation.
    Concat,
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
    /// `or`: logical or on `bool`, the optional default on `?T`.
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldName {
    Named(Ident),
    /// A tuple field such as `.0`.
    Index {
        index: u32,
        span: Span,
    },
}

/// One entry of a struct, union or tuple literal. A positional entry that is a
/// bare name, as in `.{ x }`, is either shorthand for `x: x` or a tuple element;
/// the expected type decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldInit {
    Named { name: Ident, value: ExprId },
    Positional(ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    pub stmts: List<StmtId>,
    /// The final expression without a `;`, which is the block's value.
    pub tail: Option<ExprId>,
    pub span: Span,
}

/// The condition of `if` and `while`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cond {
    Expr(ExprId),
    /// `let pat = value` or, with `mutable`, `var pat = value`.
    Let {
        mutable: bool,
        pat: PatId,
        value: ExprId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MatchArm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub span: Span,
}

/// A function or closure parameter: `comptime? pattern (: Type)?`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Param {
    /// The user attributes `[[...]]` before it; a closure's has none.
    pub user_attrs: List<ExprId>,
    pub comptime: bool,
    pub pat: PatId,
    /// Always present for function parameters; optional for closures.
    pub ty: Option<ExprId>,
    pub span: Span,
}

/// A field of a struct or union declaration or anonymous type. A positional
/// field has a type and no name; a void union field has a name and no type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldDecl {
    pub docs: List<Span>,
    /// The user attributes `[[...]]` before it; an anonymous type's has
    /// none.
    pub user_attrs: List<ExprId>,
    pub vis: Visibility,
    pub name: Option<Ident>,
    pub ty: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Variant {
    pub docs: List<Span>,
    /// The user attributes `[[...]]` before it; an anonymous enum's has
    /// none.
    pub user_attrs: List<ExprId>,
    pub name: Ident,
    pub value: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExprKind {
    Lit(Lit),
    Name(Ident),
    SelfType,
    /// `base::name`
    Path {
        base: ExprId,
        name: Ident,
    },
    /// `base.name` or `base.0`
    Field {
        base: ExprId,
        name: FieldName,
    },
    /// `base?.name` or `base?.0`
    OptField {
        base: ExprId,
        name: FieldName,
    },
    /// `callee(args)`, or `callee<inferred>(args)` with explicit inference.
    Call {
        callee: ExprId,
        inferred: Option<List<ExprId>>,
        args: List<ExprId>,
    },
    /// `f<inferred>` not followed by a call: the function `f`, a name or a
    /// path, with explicit inference arguments, used as a value.
    Instantiate {
        base: ExprId,
        inferred: List<ExprId>,
    },
    /// `@name(args)`; `name` excludes the `@`.
    Builtin {
        name: Ident,
        args: List<ExprId>,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    /// Postfix `base!`.
    Unwrap(ExprId),
    /// `T { ... }`, or `.{ ... }` when `ty` is `None`.
    StructLit {
        ty: Option<ExprId>,
        fields: List<FieldInit>,
    },
    /// `.Name`
    EnumLit(Ident),
    /// `...t`: the elements of the tuple `t`, in order. The parser makes
    /// one only as an argument of a call and as a positional field of a
    /// literal (spec 9.8.5, 9.9.4).
    Spread(ExprId),
    /// `[a, b, c]`, which is also the slice type `[T]` with one element.
    Array(List<ExprId>),
    /// `[elem; len]`, which is also the array type `[T; N]`.
    ArrayRepeat {
        elem: ExprId,
        len: ExprId,
    },
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// `lhs is rhs`, or in a `where` clause, `lhs: rhs`, which also states
    /// the type of the associated type `lhs` (`fact`).
    Is {
        lhs: ExprId,
        rhs: ExprId,
        fact: bool,
    },
    /// `expr as ty`
    Cast {
        expr: ExprId,
        ty: ExprId,
    },
    /// `lhs catch |binding| handler` or `lhs catch handler`.
    Catch {
        lhs: ExprId,
        binding: Option<PatId>,
        handler: ExprId,
    },
    Assign {
        lhs: ExprId,
        rhs: ExprId,
    },
    /// `lhs op= rhs`
    CompoundAssign {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        /// `end` is a count added to `start`.
        is_count: bool,
        inclusive: bool,
    },
    Paren(ExprId),
    Block(Block),
    Unsafe(Block),
    If {
        cond: Cond,
        then: Block,
        otherwise: Option<ExprId>,
    },
    Match {
        scrutinee: ExprId,
        arms: List<MatchArm>,
    },
    While {
        label: Option<Ident>,
        cond: Cond,
        body: Block,
    },
    For {
        label: Option<Ident>,
        pat: PatId,
        iter: ExprId,
        body: Block,
    },
    Loop {
        label: Option<Ident>,
        body: Block,
    },
    Break {
        label: Option<Ident>,
        value: Option<ExprId>,
    },
    Continue {
        label: Option<Ident>,
    },
    Return(Option<ExprId>),
    Closure {
        params: List<Param>,
        ret: Option<ExprId>,
        body: ExprId,
    },
    /// `fn(A, B): R`
    FnType {
        params: List<ExprId>,
        ret: Option<ExprId>,
    },
    /// `struct { ... }`
    StructType {
        fields: List<FieldDecl>,
    },
    /// `union { ... }`
    UnionType {
        fields: List<FieldDecl>,
    },
    /// `enum(B) { ... }`
    EnumType {
        backing: Option<ExprId>,
        variants: List<Variant>,
    },
    /// `type`, or `type(A, B)` with bounds.
    TypeType {
        bounds: Option<List<ExprId>>,
    },
    /// Stands in for an expression that failed to parse.
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldPat {
    Named {
        name: Ident,
        pat: PatId,
    },
    /// A bare name here is either shorthand for `x: x` or a tuple element; the
    /// matched type decides.
    Positional(PatId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatKind {
    Wild,
    /// `x` or `var x`. Name resolution decides whether an immutable bare name is
    /// a new binding or a reference to a constant.
    Bind {
        name: Ident,
        mutable: bool,
    },
    /// A literal, or a negated numeric literal, as an expression.
    Lit(ExprId),
    /// `a::b`, a constant or enum variant reached through a path.
    Path(ExprId),
    /// `start..end` or `start..=end`; each bound is a literal or path expression.
    Range {
        start: ExprId,
        end: ExprId,
        inclusive: bool,
    },
    /// `T { ... }` or `.{ ... }`; `rest` is a trailing `..`.
    Struct {
        ty: Option<ExprId>,
        fields: List<FieldPat>,
        rest: bool,
    },
    /// `.Name`
    EnumVariant(Ident),
    Or(List<PatId>),
    /// `pat!`, a present optional value.
    Present(PatId),
    /// Stands in for a pattern that failed to parse.
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StmtKind {
    /// `let` or, with `mutable`, `var`. `otherwise` is the block of
    /// `let pat = value else { ... }`, run when `value` does not match.
    Let {
        mutable: bool,
        pat: PatId,
        ty: Option<ExprId>,
        value: Option<ExprId>,
        otherwise: Option<ExprId>,
    },
    /// `semi` records whether the expression was followed by `;`.
    Expr {
        expr: ExprId,
        semi: bool,
    },
    Item(ItemId),
    /// `defer e;` or `defer { ... }`: the expression, run when the block is
    /// left.
    Defer(ExprId),
}

/// One attribute inside `#[...]`, such as `builtin`, `intrinsic(vec_push)`
/// or `native("io.read")`.
/// Its arguments are names and literals, never expressions, so name
/// resolution does not look them up.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Attr {
    pub name: Ident,
    pub args: List<AttrArg>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AttrArg {
    Name(Ident),
    Lit { lit: Lit, span: Span },
}

/// A parameter in `<...>`: `T` or `N: int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GenericParam {
    pub name: Ident,
    pub kind: Option<ExprId>,
    pub span: Span,
}

/// A type-constructor parameter: `T: type` in `struct Grid(T: type)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeParam {
    pub name: Ident,
    pub ty: ExprId,
    pub span: Span,
}

impl Param {
    /// Whether the parameter is evaluated at compile time: marked
    /// `comptime`, or typed `type` or `type(...)`.
    pub fn is_comptime(&self, ast: &Ast) -> bool {
        self.comptime
            || self
                .ty
                .is_some_and(|ty| matches!(ast[ty].kind, ExprKind::TypeType { .. }))
    }
}

impl FnDecl {
    /// The comptime parameters with their positions among the parameters.
    pub fn comptime_params<'a>(&self, ast: &'a Ast) -> impl Iterator<Item = (usize, &'a Param)> + 'a {
        ast.list(self.params)
            .iter()
            .enumerate()
            .filter(|(_, param)| param.is_comptime(ast))
    }

    /// The comptime parameters that are generic parameters of the
    /// function, numbered after those in `<...>`: those whose pattern is a
    /// plain name, which they must be. Each comes with its position among
    /// the parameters and its name.
    pub fn comptime_generics<'a>(&self, ast: &'a Ast) -> impl Iterator<Item = (usize, &'a Param, Ident)> + 'a {
        self.comptime_params(ast)
            .filter_map(|(position, param)| match ast[param.pat].kind {
                PatKind::Bind { name, mutable: false } => Some((position, param, name)),
                _ => None,
            })
    }

    /// The parameters passed at run time.
    pub fn runtime_params<'a>(&self, ast: &'a Ast) -> impl Iterator<Item = &'a Param> + 'a {
        ast.list(self.params).iter().filter(|param| !param.is_comptime(ast))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FnDecl {
    pub name: Ident,
    pub generics: List<GenericParam>,
    pub params: List<Param>,
    pub ret: Option<ExprId>,
    pub preds: List<ExprId>,
    /// `None` for a signature ending in `;`.
    pub body: Option<Block>,
}

/// A named struct or union.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeDecl {
    pub name: Ident,
    pub params: List<TypeParam>,
    pub preds: List<ExprId>,
    pub fields: List<FieldDecl>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EnumDecl {
    pub name: Ident,
    pub backing: Option<ExprId>,
    pub variants: List<Variant>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitDecl {
    pub name: Ident,
    pub params: List<TypeParam>,
    /// The constraint after `is`.
    pub supers: Option<ExprId>,
    pub preds: List<ExprId>,
    pub items: List<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplDecl {
    pub generics: List<GenericParam>,
    pub trait_ref: Option<ExprId>,
    pub self_ty: ExprId,
    pub preds: List<ExprId>,
    pub items: List<ItemId>,
}

/// `const NAME: T = value;`, or `const NAME(params): T = value;` with
/// parameters like a type constructor's. The value is absent for a trait's
/// associated const.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstDecl {
    pub name: Ident,
    /// Empty for a constant without parameters.
    pub params: List<TypeParam>,
    pub ty: Option<ExprId>,
    pub value: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UseTree {
    pub path: List<Ident>,
    pub kind: UseKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UseKind {
    /// `a::b` or `a::b as c`.
    Single { alias: Option<Ident> },
    /// `a::{b, c as d}`.
    Group(List<UseTree>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModDecl {
    pub name: Ident,
    pub items: List<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ItemKind {
    Fn(FnDecl),
    Struct(TypeDecl),
    Union(TypeDecl),
    Enum(EnumDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
    Const(ConstDecl),
    Use(UseTree),
    Mod(ModDecl),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Item {
    pub docs: List<Span>,
    pub attrs: List<Attr>,
    /// The user attributes `[[e1, e2]]` before it, in source order (spec
    /// 4.6.8): compile-time expressions that only reflection reads.
    pub user_attrs: List<ExprId>,
    pub vis: Visibility,
    pub kind: ItemKind,
    pub span: Span,
}
