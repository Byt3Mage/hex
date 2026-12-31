//! The syntax tree of one source file, stored flat. Expressions, patterns,
//! statements and items each live in an arena on `Ast` and refer to each
//! other by id (`ExprId`, `PatId`, `StmtId`, `ItemId`). Types are ordinary
//! expressions, so there is no separate type tree; what only a type can hold,
//! an origin, is an `Origin` on the reference it belongs to, and what only a
//! parameter can, a field list, is on its `Param`. Names are
//! interned `Symbol`s and every node carries the `Span` it was parsed from.
//!
//! The parser builds this tree; name resolution and semantic analysis read
//! it through the arena indices and attach their results in side tables
//! keyed by the same ids.

use std::{
    num::NonZeroU32,
    ops::{Index, IndexMut},
};

use super::{span::Span, symbol::Symbol};
pub use crate::list::List;
use crate::{
    index::Idx,
    list::{ArenaMark, ListArena},
};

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
    /// The module attributes `#![...]` at the start of the file.
    pub attrs: List<Attr>,
    /// Top-level items of the file, in source order.
    pub root: List<ItemId>,
    /// Every `@` call, in the order that they end in.
    pub calls: Vec<MacroCall>,
}

/// An `@` call, and what it stands as. Which are calls of macros, and not of what the
/// compiler has, only the names tell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroCall {
    pub call: ExprId,
    pub stands: Stands,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stands {
    /// An expression, or a type
    Expr,
    Pattern,
    /// A statement, which ends with the `;` that ends here
    Stmt {
        end: u32,
    },
    /// By itself among declarations, with the `;` that ends here
    Alone {
        end: u32,
    },
    /// Above this declaration
    Above(ItemId),
}

/// Arena lengths at one point in time, used to discard nodes built by a
/// failed speculative parse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AstMark {
    exprs: usize,
    pats: usize,
    stmts: usize,
    items: usize,
    calls: usize,
    lists: ListsMark,
}

impl Ast {
    pub fn mark(&self) -> AstMark {
        AstMark {
            exprs: self.exprs.len(),
            pats: self.pats.len(),
            stmts: self.stmts.len(),
            items: self.items.len(),
            calls: self.calls.len(),
            lists: self.lists.mark(),
        }
    }

    /// Drops every node and list built after `mark`.
    pub fn rewind(&mut self, mark: AstMark) {
        self.exprs.truncate(mark.exprs);
        self.pats.truncate(mark.pats);
        self.stmts.truncate(mark.stmts);
        self.items.truncate(mark.items);
        self.calls.truncate(mark.calls);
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
    FnTypeParam => fn_type_params,
    FieldDecl => field_decls,
    Cond => conds,
    SetPart => set_parts,
    GenericParam => generics,
    WherePred => preds,
    FieldName => field_names,
    FieldPath => field_paths,
    AsmBind => asm_binds,
    AsmItem => asm_items,
    AsmOperand => asm_operands,
    Attr => attrs,
    AttrArg => attr_args,
    UseTree => use_trees,
}

macro_rules! arena_id {
    ($id:ident, $node:ty, $field:ident, $alloc:ident) => {
        /// One more than the index, so an `Option` of it is no larger.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $id(NonZeroU32);

        impl $id {
            #[inline]
            pub fn index(self) -> usize {
                (self.0.get() - 1) as usize
            }
        }

        impl Idx for $id {
            #[inline]
            fn index(self) -> usize {
                $id::index(self)
            }

            #[inline]
            fn from_index(index: usize) -> Self {
                $id(NonZeroU32::MIN.saturating_add(index as u32))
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
                let id = $id::from_index(self.$field.len());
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
    /// `c"text"`, without the zero byte that ends it.
    CStr(Symbol),
    Char(char),
    Bool(bool),
}

impl Lit {
    pub fn float(value: f64) -> Lit {
        Lit::Float(value.to_bits())
    }
}

/// The type a number's suffix names, as `u8` in `0xFFu8` (spec 2.3.8). It is
/// that type whatever its name means where the number is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumberType {
    Int {
        signed: bool,
        bits: u8,
    },
    /// `isize` or `usize`.
    Size {
        signed: bool,
    },
    F32,
    F64,
}

impl NumberType {
    /// The number type `name` names.
    pub fn parse(name: &str) -> Option<NumberType> {
        let signed = match name {
            "f32" => return Some(NumberType::F32),
            "f64" => return Some(NumberType::F64),
            _ if name.starts_with('i') => true,
            _ if name.starts_with('u') => false,
            _ => return None,
        };
        let width = &name[1..];
        if width == "size" {
            return Some(NumberType::Size { signed });
        }
        if width.starts_with('0') || !width.bytes().all(|byte| byte.is_ascii_digit()) {
            return None;
        }
        let bits = width.parse().ok().filter(|bits| (1..=64).contains(bits))?;
        Some(NumberType::Int { signed, bits })
    }

    pub fn is_float(self) -> bool {
        matches!(self, NumberType::F32 | NumberType::F64)
    }
}

impl std::fmt::Display for NumberType {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let letter = |signed: bool| if signed { 'i' } else { 'u' };
        match *self {
            NumberType::Int { signed, bits } => write!(out, "{}{bits}", letter(signed)),
            NumberType::Size { signed } => write!(out, "{}size", letter(signed)),
            NumberType::F32 => out.write_str("f32"),
            NumberType::F64 => out.write_str("f64"),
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
    /// `*x`: a dereference, or `*T`: a raw pointer type.
    Deref,
    /// `*mut T`
    RawMut,
    /// `*own T`
    RawOwn,
    /// `?T`
    Optional,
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
    /// `+%`, `-%`, and `*%`: wrapping arithmetic.
    AddWrap,
    SubWrap,
    MulWrap,
    /// `+|`, `-|`, `*|`, and `<<|`: saturating arithmetic.
    AddSat,
    SubSat,
    MulSat,
    ShlSat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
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

/// An origin: `'o`, `'static`, or `'w.players`, the origin of a field behind
/// the parameter `w` (spec 10.8.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Origin {
    /// Spelled with its `'`.
    pub name: Ident,
    pub path: List<FieldName>,
    pub span: Span,
}

/// `f` or `f.g`: one entry of a field list `T::{f, g.h}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldPath {
    pub names: List<FieldName>,
    pub span: Span,
}

/// One entry of a struct, union, array, or tuple literal. A positional entry that is a
/// bare name, as in `.{ x }`, is either shorthand for `x: x` or a tuple element;
/// the expected type decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldInit {
    Named {
        name: Ident,
        value: ExprId,
    },
    /// Also `...e`, a `Spread`: the elements of a tuple, or, last in the
    /// literal of a struct with named fields, the struct the other fields
    /// come from (spec 9.9.4, 9.9.6).
    Positional(ExprId),
    /// `...` alone, the last entry: the other fields come from
    /// `Default::default()`. The span is its own.
    Default(Span),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    pub stmts: List<StmtId>,
    /// The final expression without a `;`, which is the block's value.
    pub tail: Option<ExprId>,
    pub span: Span,
}

/// One of the parts after an `is`, with `|` between them.
#[derive(Clone, Copy, Debug)]
pub enum SetPart {
    One(ExprId),
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
}

impl SetPart {
    /// The expressions in it, in source order.
    pub fn exprs(self) -> impl Iterator<Item = ExprId> {
        let (first, second) = match self {
            SetPart::One(expr) => (Some(expr), None),
            SetPart::Range { start, end, .. } => (start, end),
        };
        first.into_iter().chain(second)
    }
}

/// One part of the condition of an `if` or a `while`, which is a list of
/// them separated by commas and holds when every part does (spec 9.11.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cond {
    Expr(ExprId),
    /// `pat := value` or, with `mutable`, `mut pat := value`.
    Bind {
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
    /// The `{f, g.h}` of a function's parameter `x: &mut T::{f, g.h}`: the only
    /// fields it uses. It is no part of the type, and empty when all may be
    /// used (spec 10.12).
    pub fields: List<FieldPath>,
    pub span: Span,
}

/// A field of a struct or union declaration or anonymous type. A positional
/// field has a type and no name; a void union field has a name and no type,
/// and may have the value of its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldDecl {
    pub docs: List<Span>,
    /// The user attributes `[[...]]` before it; an anonymous type's has
    /// none.
    pub user_attrs: List<ExprId>,
    pub vis: Visibility,
    pub name: Option<Ident>,
    pub ty: Option<ExprId>,
    /// The value after `=` of a void variant of a named tagged union.
    pub value: Option<ExprId>,
    pub span: Span,
}

/// A parameter of a function type: `A` or `a: A`. The name is one that origins
/// in the type may hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FnTypeParam {
    pub name: Option<Ident>,
    pub ty: ExprId,
    pub span: Span,
}

/// What comes before `fn` in a declaration or a function type:
/// `unsafe extern "C"`, each optional.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FnQuals {
    pub is_unsafe: bool,
    /// The string after `extern`, such as `C`, without its quotes.
    pub abi: Option<Ident>,
}

/// How a call goes through a function value, which picks the call trait that a
/// function type stands for among the bounds of `type` and `any` (spec 6.5.5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CallBy {
    /// `fn(A): R`: `Call`. Every other function type is this.
    #[default]
    Shared,
    /// `mut fn(A): R`: `CallMut`.
    Mut,
    /// `move fn(A): R`: `CallOnce`.
    Move,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExprKind {
    Lit(Lit),
    /// A number with a suffix, as `5u3`.
    Suffixed {
        lit: Lit,
        ty: NumberType,
    },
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
    /// `@path(args) { source }`: a call that has a path or a source, so only a macro's.
    /// `source` is what is between the braces.
    Macro {
        path: List<Ident>,
        args: List<ExprId>,
        source: Option<Span>,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    /// `T { ... }`, or `.{ ... }` when `ty` is `None`.
    StructLit {
        ty: Option<ExprId>,
        fields: List<FieldInit>,
    },
    /// `.name`: a void variant of the union expected.
    Variant(Ident),
    /// `...t`: the elements of the tuple `t`, in order. The parser makes
    /// one only as an argument of a call and as a positional field of a
    /// literal (spec 9.8.5, 9.9.4).
    Spread(ExprId),
    /// An origin as an argument, as in `Iter(T, 'o)`.
    Origin(Origin),
    /// `[a, b, c]`, which is also the slice type `[T]` with one element.
    Array(List<ExprId>),
    /// `[elem; len]`, the array type `[T; N]`.
    ArrayType {
        elem: ExprId,
        len: ExprId,
    },
    /// `[elem ** len]`: an array of `len` copies of `elem`.
    ArrayRepeat {
        elem: ExprId,
        len: ExprId,
    },
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    /// `&x`, `&mut x`, `&T`, or `&mut T`, and with an origin `&'o T`.
    Ref {
        mutable: bool,
        origin: Option<Origin>,
        operand: ExprId,
    },
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// `lhs is a | b`: whether a type meets a constraint, the one part of `set`, or the
    /// type with the values of `lhs` that are in `set`.
    Is {
        lhs: ExprId,
        set: List<SetPart>,
    },
    /// `ok!error`: the result type.
    Result {
        ok: ExprId,
        error: ExprId,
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
        cond: List<Cond>,
        then: Block,
        otherwise: Option<ExprId>,
    },
    Match {
        scrutinee: ExprId,
        arms: List<MatchArm>,
    },
    While {
        label: Option<Ident>,
        cond: List<Cond>,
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
        /// `move |...|`: every capture is moved.
        moves: bool,
        params: List<Param>,
        ret: Option<ExprId>,
        body: ExprId,
    },
    /// `fn(A, b: B): R`, after its qualifiers.
    FnType {
        call: CallBy,
        quals: FnQuals,
        params: List<FnTypeParam>,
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
    /// `comptime t: pat`, only in the pattern of a match arm: every variant
    /// of a union, with its tag in `t` (spec 9.12.16). `tag` is the pattern
    /// `comptime t`.
    Comptime {
        tag: PatId,
        pat: PatId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatKind {
    Wild,
    /// `x` or `mut x`. Name resolution decides whether an immutable bare name is
    /// a new binding or a reference to a constant.
    Bind {
        name: Ident,
        mutable: bool,
    },
    /// A literal, or a negated numeric literal, as an expression.
    Lit(ExprId),
    /// `a::b`, a constant or a union's variant reached through a path.
    Path(ExprId),
    /// `start..end`, `start..=end`, or one with an end left out; each bound is a literal or
    /// path expression.
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    /// `T { ... }` or `.{ ... }`; `rest` is a trailing `..`.
    Struct {
        ty: Option<ExprId>,
        fields: List<FieldPat>,
        rest: bool,
    },
    /// `.name`: a variant of the matched union, by its tag alone.
    Variant(Ident),
    /// `@name(...)`: the pattern that a macro gives.
    Macro(ExprId),
    /// `comptime name`, only as the whole pattern of a match arm: every
    /// value of a `bool` or an all-void union (spec 9.12.16); or the tag of a
    /// `FieldPat::Comptime`.
    Comptime(Ident),
    /// `[a, b, ..rest]`: an array or slice, element by element.
    Slice(List<PatId>),
    /// `..`, `..rest`, or `..mut rest` among the elements of a `Slice`, and
    /// nowhere else, at most once.
    Rest {
        name: Option<Ident>,
        mutable: bool,
    },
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
    /// `pat := value;`, `pat: ty = value;`, or `pat: ty;`, each with a leading
    /// `mut` when `mutable`. `otherwise` is the block of
    /// `pat := value else { ... };`, run when `value` does not match.
    Decl {
        mutable: bool,
        pat: PatId,
        ty: Option<ExprId>,
        value: Option<ExprId>,
        otherwise: Option<ExprId>,
    },
    /// `comptime pat := value;` or `comptime pat: ty = value;`, whose names stand for what
    /// is computed at compile time.
    Comptime {
        pat: PatId,
        ty: Option<ExprId>,
        value: ExprId,
    },
    /// `semi` records whether the expression was followed by `;`.
    Expr {
        expr: ExprId,
        semi: bool,
    },
    Item(ItemId),
    /// `defer e;` or `defer { ... }`: the expression, run when the block is
    /// left. With `on_error` it is `errdefer`, run only when the function
    /// returns a failure, which `errdefer |r| e;` binds.
    Defer {
        on_error: bool,
        binding: Option<PatId>,
        body: ExprId,
    },
    Asm(AsmBlock),
}

/// `asm x86_64 [rax: ret] { ... }` (spec 14.8).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AsmBlock {
    pub isa: Ident,
    pub binds: List<AsmBind>,
    pub items: List<AsmItem>,
    pub span: Span,
}

/// One entry of the list before an `asm` block: what a register holds, or that
/// the block changes it (spec 14.8.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AsmBind {
    pub reg: Ident,
    pub value: AsmValue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AsmValue {
    /// `rdi: e`: holds the value of `e` when the block starts.
    In(ExprId),
    /// `rax: mut p`: also stored in the place `p` afterwards.
    Out(ExprId),
    /// `rcx: _`: only changed.
    Changed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AsmItem {
    /// `name:`
    Label(Ident),
    /// `lock add [rdi], 1;`. A mnemonic holds its dotted parts, as `b.eq`
    /// and `vadd.f32` do.
    Inst {
        prefixes: List<Ident>,
        mnemonic: Ident,
        operands: List<AsmOperand>,
        span: Span,
    },
}

/// One operand, as its instruction set writes it. The parser fixes only its
/// shape: whether a name is a register, a place, a label, or a symbol is
/// decided with the instruction set's tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AsmOperand {
    /// A register, a place, a label, a symbol, or an immediate. A vector
    /// arrangement such as `v0.4s` is a field of the register.
    Expr(ExprId),
    /// `r0!`, as in `ldm r0!, {r1}`: a register that is written back.
    Writeback(ExprId),
    Mem(AsmMem),
    /// `{r4 - r7, lr}`, `{v0.s, v1.s}[1]` with a `lane`, or `{r0, pc}^` with
    /// `caret`.
    RegList {
        regs: List<ExprId>,
        lane: Option<ExprId>,
        caret: bool,
    },
    /// `lsl 3` or `uxtw 2`: a shift or extension of the operand before it.
    Modified {
        name: Ident,
        amount: ExprId,
    },
    /// `zmm1{k1}{z}`
    Masked {
        reg: ExprId,
        mask: AsmMask,
    },
    /// `{sae}` or `{rn-sae}`: how a vector instruction rounds.
    Rounding(Ident),
}

/// `fs:[base + (index * scale) + offset]: u32`, with everything around the
/// brackets optional.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AsmMem {
    pub segment: Option<Ident>,
    pub address: ExprId,
    /// `[x0 + 8]!`: the address is written back to its base.
    pub writeback: bool,
    pub mask: Option<AsmMask>,
    /// `[rdi]{1to16}`: one element read into every lane.
    pub broadcast: Option<Ident>,
    pub width: Option<ExprId>,
}

/// `{k1}`, or `{k1}{z}` when `zeroing`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AsmMask {
    pub reg: Ident,
    pub zeroing: bool,
}

/// One attribute inside `#[...]` or `#![...]`, such as `builtin`,
/// `intrinsic(vec_push)`, or `repr(C, align(64))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Attr {
    /// Written inside `unsafe(...)`.
    pub is_unsafe: bool,
    pub name: Ident,
    pub args: List<AttrArg>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AttrArg {
    /// `C`, or `align(64)` with an expression. The name belongs to the
    /// attribute, so name resolution does not look it up.
    Name {
        name: Ident,
        arg: Option<ExprId>,
    },
    /// A path of two segments or more, looked up where the attribute is.
    Path(ExprId),
    Lit {
        lit: Lit,
        span: Span,
    },
}

/// A parameter in the `<...>` of a function or impl, or in the `(...)` of a
/// type, trait, or constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GenericParam {
    pub name: Ident,
    pub kind: GenericKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenericKind {
    /// `T: type` or `N: int`; `T` alone, only in `<...>`, is `None`.
    Value(Option<ExprId>),
    /// `'a`, or `'a: 'b` with the origin it outlives.
    Origin { outlives: Option<Origin> },
}

/// One item of a `where`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WherePred {
    /// A `bool` expression.
    Expr(ExprId),
    /// `P: K`: the associated type `P` has the type `K` (spec 7.4.2).
    Bound { subject: ExprId, bound: ExprId },
    /// `'a: 'b`
    Outlives { origin: Origin, bound: Origin },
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
    pub quals: FnQuals,
    pub name: Ident,
    pub generics: List<GenericParam>,
    pub params: List<Param>,
    /// Its parameters end in `...`; only a function of a foreign block may.
    pub variadic: bool,
    pub ret: Option<ExprId>,
    pub preds: List<WherePred>,
    /// `None` for a signature ending in `;`.
    pub body: Option<Block>,
}

/// `comptime { ... }` that stands on its own, in a module or a type. It gives `void`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComptimeBlock {
    /// Where the `comptime` is.
    pub keyword: Span,
    pub block: ExprId,
}

/// A named struct or union.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeDecl {
    /// Declared `raw union`; never set on a struct.
    pub raw: bool,
    /// The `B` of a packed `struct(B)`, or of a `union(B)` with that tag type.
    pub backing: Option<ExprId>,
    pub name: Ident,
    pub params: List<GenericParam>,
    pub preds: List<WherePred>,
    pub fields: List<FieldDecl>,
    /// Those between its fields, which are run for each set of arguments.
    pub blocks: List<ExprId>,
    /// A union whose last entry is `_`: it may hold values not listed (spec
    /// 5.3.8).
    pub open: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitDecl {
    pub is_unsafe: bool,
    pub name: Ident,
    pub params: List<GenericParam>,
    /// The constraint after `is`.
    pub supers: Option<ExprId>,
    pub preds: List<WherePred>,
    pub items: List<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplDecl {
    pub is_unsafe: bool,
    pub generics: List<GenericParam>,
    pub trait_ref: Option<ExprId>,
    pub self_ty: ExprId,
    pub preds: List<WherePred>,
    pub items: List<ItemId>,
}

/// `const NAME: T = value;`, or `const NAME(params): T = value;` with
/// parameters like a type constructor's. The value is absent for a trait's
/// associated const.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstDecl {
    pub name: Ident,
    /// Empty for a constant without parameters.
    pub params: List<GenericParam>,
    pub ty: Option<ExprId>,
    pub value: Option<ExprId>,
}

/// `static NAME: T = value;`. The value is absent in a foreign block, and only
/// there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StaticDecl {
    pub name: Ident,
    pub ty: ExprId,
    pub value: Option<ExprId>,
}

/// `extern "C" { ... }`: functions without bodies and statics without values,
/// which other code defines (spec 10.22.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ForeignBlock {
    pub abi: Ident,
    pub items: List<ItemId>,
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
    /// The module attributes `#![...]` at the start of its body.
    pub attrs: List<Attr>,
    pub items: List<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ItemKind {
    Fn(FnDecl),
    Struct(TypeDecl),
    Union(TypeDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
    Const(ConstDecl),
    Static(StaticDecl),
    Use(UseTree),
    Mod(ModDecl),
    /// `extern struct Name;`: a type whose layout only other code knows.
    ForeignType(Ident),
    Foreign(ForeignBlock),
    /// `comptime { ... }` in a module: a block that is run once.
    Comptime(ComptimeBlock),
    /// `@name(...);`: the declarations that a macro gives.
    Macro(ExprId),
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
    /// Where the declaration itself starts, after its attributes and its `pub`.
    pub decl: u32,
    pub span: Span,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every pass reads every node, so a node's size is a cost of all of them.
    #[test]
    fn nodes_stay_small() {
        assert_eq!(size_of::<Expr>(), 56);
        assert_eq!(size_of::<Pat>(), 24);
        assert_eq!(size_of::<Stmt>(), 48);
        assert_eq!(size_of::<Item>(), 124);
        assert_eq!(size_of::<Option<ExprId>>(), 4);
        assert_eq!(size_of::<Option<Ident>>(), 12);
    }
}
