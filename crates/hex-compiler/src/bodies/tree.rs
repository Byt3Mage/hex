//! The typed tree of one body. It says everything the source leaves to
//! inference: each expression has its type, each call names its function and
//! the arguments for that function's parameters, and each coercion, borrow,
//! and dereference that is not written is a node of its own.
//!
//! Expressions that name places (spec 10.2) are not told apart from others by
//! their type but by their kind (`Body::is_place`). A node that uses a place
//! as a value reads it, which copies or moves; which of the two is decided
//! when the tree is lowered.

use std::ops::{Index, IndexMut};

use hex_syntax::{
    ast::{BinOp, ExprId, Ident, UnOp},
    list::List,
    span::Span,
    symbol::Symbol,
};

use crate::{
    diagnostics::Diagnostic,
    resolve::{DefId, LocalId},
    types::{
        closures::CallKind,
        ty::{Arg, ClosureId, GenericId, TyId, ValueId},
    },
};

/// An expression of a `Body`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Node(pub u32);

/// A pattern of a `Body`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PatNode(pub u32);

#[derive(Clone, Debug)]
pub struct Body {
    pub def: DefId,
    /// The run-time parameters, with the types of the signature.
    pub params: Vec<(PatNode, TyId)>,
    pub ret: TyId,
    /// By `LocalId`, closures' locals included.
    pub locals: Vec<Local>,
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    /// `None` when there is nothing to check, as for a function without a
    /// body.
    pub root: Option<Node>,
    pub closures: Vec<ClosureBody>,
    /// The type that each `some(...)` of the result stands for, by index.
    pub opaques: Vec<TyId>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Copy, Debug)]
pub struct Local {
    pub name: Ident,
    pub ty: TyId,
    /// The type as it is written, whose origins the borrow checker reads.
    pub declared: Option<TyId>,
    pub mutable: bool,
    /// Declared with no value, so an assignment gives it its first.
    pub late: bool,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: Kind,
    pub ty: TyId,
    pub span: Span,
}

/// A function with the arguments for its parameters and those of the trait or
/// impl it is in, in the order of `Db::member_args`. For a trait's method,
/// the type that implements it is the first, and the impl is found from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnRef {
    pub def: DefId,
    pub args: List<Arg>,
}

/// A conversion the source does not write (spec 9.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coercion {
    /// `never` to any type.
    Never,
    /// `T` to `?T`.
    Wrap,
    /// `&[T; N]` to `&[T]`, or the same behind `&mut`.
    Slice,
    /// `&T` to `&any(...)`, with a vtable.
    Object,
    /// `&any(A, B)` to `&any(A)`.
    Upcast,
    /// A closure with no captures to a function value.
    Function,
    /// A function value to one that promises less.
    Weaken,
    /// An anonymous union to one with more variants.
    Widen,
    /// A reference to a raw pointer.
    Raw,
    /// A reference to a struct, to a view of some of its fields.
    View,
}

#[derive(Clone, Debug)]
pub enum Kind {
    /// It has an error, which is reported.
    Error,
    Int(i128),
    /// The bits of an `f64`.
    Float(u64),
    Str(Symbol),
    Char(char),
    Bool(bool),
    Null,
    Void,

    Local(LocalId),
    Static(DefId),
    /// A constant, with the arguments as in `FnRef`.
    Const(FnRef),
    /// A parameter known at compile time, used as a value.
    Generic(GenericId),
    Fn(FnRef),

    /// A struct or tuple, by the index of each field, in the order written.
    ///
    /// For `...t` here, in an array, and in the arguments of a call, there is
    /// a `Field` for each element, all with the one node of `t` as their
    /// base, which is evaluated once.
    Struct(Vec<(u32, Node)>),
    /// A struct with these fields, and the others from `rest`, a value of the
    /// same type that is evaluated after them (spec 9.9.6).
    Update {
        fields: Vec<(u32, Node)>,
        rest: Node,
    },
    Union {
        variant: u32,
        /// `None` for a `void` variant, written by its name alone.
        payload: Option<Node>,
    },
    /// An array or a vector.
    Array(Vec<Node>),
    Repeat {
        elem: Node,
        len: ValueId,
    },

    Field {
        base: Node,
        index: u32,
    },
    /// The payload of a variant as an optional (spec 9.7.3). It is a value,
    /// but `opt!` and `opt?.f` reach the payload where it is.
    Payload {
        base: Node,
        variant: u32,
    },
    /// A reference to the payload of a variant, as an optional: `&u.f`.
    PayloadRef {
        mutable: bool,
        base: Node,
        variant: u32,
    },
    /// An element of an array, slice, or vector.
    Index {
        base: Node,
        index: Node,
    },
    /// The part of an array, slice, or string between two bounds.
    Slice {
        base: Node,
        start: Option<Node>,
        end: Option<Node>,
        /// `end` is a count added to `start`.
        is_count: bool,
        inclusive: bool,
    },
    /// The elements `start..end` of a tuple.
    TupleSlice {
        base: Node,
        start: u32,
        end: u32,
    },
    /// The place behind a reference or a raw pointer.
    Deref(Node),
    /// The value inside the optional place, which is not `null` here.
    OptValue(Node),

    Borrow {
        mutable: bool,
        place: Node,
    },
    /// `@raw(p)` or `@raw_mut(p)`.
    RawBorrow {
        mutable: bool,
        place: Node,
    },

    Call {
        callee: FnRef,
        args: Vec<Node>,
    },
    /// A call of a function value.
    CallValue {
        callee: Node,
        args: Vec<Node>,
    },
    /// A call through `Call`, `CallMut`, or `CallOnce`, of the place `callee`.
    CallTrait {
        callee: Node,
        /// `None` until the closure's captures are known.
        kind: Option<CallKind>,
        args: Vec<Node>,
    },
    /// A builtin that the checker types itself.
    Special {
        def: DefId,
        args: Vec<Node>,
    },

    /// The value of the trait object that the reference points at, as the
    /// type in the expression's type, or `null` when it is of another.
    ObjectCast(Node),
    /// The `TypeId` of the value that the reference points at.
    ObjectTypeId(Node),

    /// An operator of the built-in types.
    Unary {
        op: UnOp,
        operand: Node,
    },
    Binary {
        op: BinOp,
        lhs: Node,
        rhs: Node,
    },
    /// `opt or other`
    OptOr {
        opt: Node,
        other: Node,
    },
    /// `opt!`, a place when the optional is one or is a `Payload` of one.
    Unwrap(Node),
    /// `null` when `base` is, and otherwise `body`, which reads the value as
    /// `OptValue(base)`, as an optional.
    OptChain {
        base: Node,
        body: Node,
    },
    Range {
        start: Option<Node>,
        end: Option<Node>,
        is_count: bool,
        inclusive: bool,
    },

    Assign {
        place: Node,
        value: Node,
    },
    AssignOp {
        op: BinOp,
        place: Node,
        value: Node,
        /// The trait's method; `None` for an operator of the built-in types.
        method: Option<FnRef>,
    },
    Coerce {
        how: Coercion,
        value: Node,
    },
    /// `x as T`, to the type of the expression.
    Cast(Node),

    Block {
        stmts: Vec<Stmt>,
        tail: Option<Node>,
    },
    If {
        cond: Vec<Cond>,
        then: Node,
        otherwise: Option<Node>,
    },
    Match {
        scrutinee: Node,
        arms: Vec<Arm>,
    },
    /// The loops are named by their expression in the source, which `Break`
    /// and `Continue` hold.
    While {
        id: ExprId,
        cond: Vec<Cond>,
        body: Node,
    },
    Loop {
        id: ExprId,
        body: Node,
    },
    For {
        id: ExprId,
        /// The iterator.
        iter: Node,
        next: FnRef,
        pat: PatNode,
        body: Node,
    },
    Break {
        target: ExprId,
        value: Option<Node>,
    },
    Continue {
        target: ExprId,
    },
    Return(Option<Node>),

    Try {
        value: Node,
        branch: FnRef,
        from_residual: FnRef,
    },
    Catch {
        value: Node,
        branch: FnRef,
        binding: Option<PatNode>,
        handler: Node,
    },
    /// By its index in `Body::closures`.
    Closure(u32),
    /// An expression that runs at compile time.
    Comptime(Node),
}

/// One part of a condition (spec 9.11.10).
#[derive(Clone, Copy, Debug)]
pub enum Cond {
    Expr(Node),
    Bind { pat: PatNode, value: Node },
}

#[derive(Clone, Copy, Debug)]
pub struct Arm {
    pub pat: PatNode,
    pub guard: Option<Node>,
    pub body: Node,
}

#[derive(Clone, Copy, Debug)]
pub enum Stmt {
    Let {
        pat: PatNode,
        value: Option<Node>,
        otherwise: Option<Node>,
    },
    Expr(Node),
    Defer {
        on_error: bool,
        binding: Option<PatNode>,
        body: Node,
    },
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub ty: TyId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Error,
    Wild,
    Bind {
        local: LocalId,
        /// The binding is a reference to the matched part, and whether it is
        /// `&mut`; `None` when it holds the part.
        by_ref: Option<bool>,
    },
    /// An integer, a `bool`, or a `char`, as in `types::value`.
    Value(i128),
    /// The bits of an `f64`.
    Float(u64),
    Str(Symbol),
    /// A constant whose value is not known here.
    Const(FnRef),
    /// From the first to the second, both included.
    Range(i128, i128),
    /// The fields that have a pattern, by index.
    Struct(Vec<(u32, PatNode)>),
    Union {
        variant: u32,
        /// `None` when only the variant is tested, whatever its payload.
        payload: Option<PatNode>,
    },
    Null,
    Present(PatNode),
    Slice {
        front: Vec<PatNode>,
        /// Whether there is a `..`.
        rest: bool,
        /// The binding of the elements it stands for.
        middle: Option<PatNode>,
        back: Vec<PatNode>,
    },
    Or(Vec<PatNode>),
    /// Matches what a reference points at.
    Deref(PatNode),
}

#[derive(Clone, Debug)]
pub struct ClosureBody {
    pub id: ClosureId,
    pub expr: ExprId,
    pub moves: bool,
    pub params: Vec<PatNode>,
    /// `None` when its body has an error that kept it from being checked.
    pub body: Option<Node>,
    pub captures: Vec<Capture>,
}

/// A step from a place to one in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Field(u32),
    Deref,
}

/// How a closure takes a place it uses, weakest first (spec 10.14.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CaptureMode {
    Shared,
    Mutable,
    /// It is moved in, or copied when its type is `Copy`.
    Move,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Capture {
    pub local: LocalId,
    pub path: Vec<Step>,
    pub mode: CaptureMode,
    /// The type of the captured place.
    pub ty: TyId,
}

impl Index<Node> for Body {
    type Output = Expr;

    fn index(&self, node: Node) -> &Expr {
        &self.exprs[node.0 as usize]
    }
}

impl IndexMut<Node> for Body {
    fn index_mut(&mut self, node: Node) -> &mut Expr {
        &mut self.exprs[node.0 as usize]
    }
}

impl Index<PatNode> for Body {
    type Output = Pat;

    fn index(&self, pat: PatNode) -> &Pat {
        &self.pats[pat.0 as usize]
    }
}

impl IndexMut<PatNode> for Body {
    fn index_mut(&mut self, pat: PatNode) -> &mut Pat {
        &mut self.pats[pat.0 as usize]
    }
}

impl Body {
    /// What the place of the value in the optional `node` is a part of: the
    /// union, when the optional is a payload read from one.
    pub fn optional_place(&self, node: Node) -> Node {
        match self[node].kind {
            Kind::Payload { base, .. } => base,
            _ => node,
        }
    }

    /// Whether `node` names a place (spec 10.2.1). A part of a value that is
    /// not in a place is not one either.
    pub fn is_place(&self, node: Node) -> bool {
        let mut node = node;
        loop {
            node = match self[node].kind {
                Kind::Local(_) | Kind::Static(_) | Kind::Const(_) | Kind::Deref(_) => return true,
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => base,
                Kind::OptValue(base) | Kind::Unwrap(base) => self.optional_place(base),
                _ => return false,
            };
        }
    }
}

impl Kind {
    /// Calls `f` with each expression directly in this one. The body of a
    /// closure is not in it.
    pub fn each_child(&self, f: &mut dyn FnMut(Node)) {
        let cond = |parts: &[Cond], f: &mut dyn FnMut(Node)| {
            for part in parts {
                match *part {
                    Cond::Expr(node) | Cond::Bind { value: node, .. } => f(node),
                }
            }
        };
        match self {
            Kind::Error
            | Kind::Int(_)
            | Kind::Float(_)
            | Kind::Str(_)
            | Kind::Char(_)
            | Kind::Bool(_)
            | Kind::Null
            | Kind::Void
            | Kind::Local(_)
            | Kind::Static(_)
            | Kind::Const(_)
            | Kind::Generic(_)
            | Kind::Fn(_)
            | Kind::Continue { .. }
            | Kind::Closure(_) => {}
            Kind::Struct(fields) => fields.iter().for_each(|&(_, node)| f(node)),
            Kind::Update { fields, rest } => {
                fields.iter().for_each(|&(_, node)| f(node));
                f(*rest);
            }
            Kind::Union { payload: node, .. } | Kind::Break { value: node, .. } | Kind::Return(node) => {
                node.iter().for_each(|&node| f(node));
            }
            Kind::Array(nodes) | Kind::Call { args: nodes, .. } | Kind::Special { args: nodes, .. } => {
                nodes.iter().for_each(|&node| f(node));
            }
            Kind::CallValue { callee, args } | Kind::CallTrait { callee, args, .. } => {
                f(*callee);
                args.iter().for_each(|&node| f(node));
            }
            Kind::Repeat { elem: node, .. }
            | Kind::Field { base: node, .. }
            | Kind::Payload { base: node, .. }
            | Kind::PayloadRef { base: node, .. }
            | Kind::TupleSlice { base: node, .. }
            | Kind::Deref(node)
            | Kind::OptValue(node)
            | Kind::Borrow { place: node, .. }
            | Kind::RawBorrow { place: node, .. }
            | Kind::Unary { operand: node, .. }
            | Kind::Unwrap(node)
            | Kind::ObjectCast(node)
            | Kind::ObjectTypeId(node)
            | Kind::Coerce { value: node, .. }
            | Kind::Cast(node)
            | Kind::Loop { body: node, .. }
            | Kind::Try { value: node, .. }
            | Kind::Comptime(node) => f(*node),
            Kind::Index { base: a, index: b }
            | Kind::Binary { lhs: a, rhs: b, .. }
            | Kind::OptOr { opt: a, other: b }
            | Kind::OptChain { base: a, body: b }
            | Kind::Assign { place: a, value: b }
            | Kind::AssignOp { place: a, value: b, .. }
            | Kind::For { iter: a, body: b, .. }
            | Kind::Catch { value: a, handler: b, .. } => {
                f(*a);
                f(*b);
            }
            Kind::Slice { base, start, end, .. } => {
                f(*base);
                start.iter().chain(end).for_each(|&node| f(node));
            }
            Kind::Range { start, end, .. } => start.iter().chain(end).for_each(|&node| f(node)),
            Kind::Block { stmts, tail } => {
                for stmt in stmts {
                    match *stmt {
                        Stmt::Let { value, otherwise, .. } => value.iter().chain(&otherwise).for_each(|&node| f(node)),
                        Stmt::Expr(node) | Stmt::Defer { body: node, .. } => f(node),
                    }
                }
                tail.iter().for_each(|&node| f(node));
            }
            Kind::If { cond: test, then, otherwise } => {
                cond(test, f);
                f(*then);
                otherwise.iter().for_each(|&node| f(node));
            }
            Kind::While { cond: test, body, .. } => {
                cond(test, f);
                f(*body);
            }
            Kind::Match { scrutinee, arms } => {
                f(*scrutinee);
                for arm in arms {
                    arm.guard.iter().for_each(|&node| f(node));
                    f(arm.body);
                }
            }
        }
    }
}
