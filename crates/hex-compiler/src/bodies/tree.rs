//! The typed tree of one body. It says everything the source leaves to
//! inference: each expression has its type, each call names its function and
//! the arguments for that function's parameters, and each coercion, borrow,
//! and dereference that is not written is a node of its own.
//!
//! Expressions that name places (spec 10.2) are not told apart from others by
//! their type but by their kind (`Body::is_place`). A node that uses a place
//! as a value reads it, which copies or moves; which of the two is decided
//! when the tree is lowered.

use std::{
    ops::{Index, IndexMut},
    rc::Rc,
};

use hex_syntax::{
    ast::{BinOp, ExprId, Ident, UnOp},
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
    symbol::Symbol,
};

use crate::{
    asm::Block,
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, LocalId, ScopeId},
    types::{
        closures::CallKind,
        items::Written,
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
    /// The type of the result as the signature says it.
    pub ret: TyId,
    /// The type of the value it gives: `ret` with its origins erased, and with
    /// what each `some(...)` stands for in its place.
    pub result: TyId,
    /// By `LocalId`, closures' locals included. After those that the source declares
    /// come the ones that further copies of a part of it have for them.
    pub locals: Vec<Local>,
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    /// `None` when there is nothing to check, as for a function without a
    /// body.
    pub root: Option<Node>,
    pub closures: Vec<ClosureBody>,
    /// What depends on arguments for the parameters. A body with any is only the start
    /// of its instances, and is not lowered itself.
    pub varying: Vec<Varying>,
    /// What was asked of its closures, when it has instances.
    pub asked: Asked,
    /// How many copies of parts of it were made (spec 12.5.8).
    pub copies: usize,
    /// The calls of `deref` and `index` that a place stands for, which are made
    /// when the place is found (spec 9.1.2). Each is the pointer of a `Deref`,
    /// and its first argument is a `Borrow`.
    pub overloaded: HashSet<Node>,
    /// The type that each `some(...)` of the result stands for, by index.
    pub opaques: Vec<TyId>,
    pub diagnostics: Vec<Diagnostic>,
}

/// What the closures of a body have to be, as far as it depends on what they capture.
#[derive(Clone, Debug, Default)]
pub struct Asked {
    pub traits: Vec<AskedTrait>,
    /// What is written with one.
    pub written: Vec<(Span, Written)>,
}

/// `ty` implements `def` with these arguments, and a closure is in one of them.
#[derive(Clone, Copy, Debug)]
pub struct AskedTrait {
    pub ty: TyId,
    pub def: DefId,
    pub args: List<Arg>,
    pub span: Span,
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
    /// Whether a literal with no type before it gave it its type.
    pub from_literal: bool,
    /// The closure that declares it, by its index in `Body::closures`.
    pub closure: Option<u32>,
}

/// What code that runs at compile time does with types and values that it computes, and
/// that a call elsewhere has to know while it is checked (spec 7.5.9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Later {
    /// A call of the function `of`, or the type that the type constructor or alias `of`
    /// gives. The first arguments of the call are those for the parameters `places` of it,
    /// and something stands in for them in `of`.
    Apply { of: FnRef, places: List<u32> },
    /// The description of a type as the module `from` sees it.
    TypeInfo { from: DefId },
    /// Whether a type implements what is in `bounds`, a `type(...)`.
    Satisfies { bounds: TyId },
}

/// What a name of the source stands for, when that is not the local of its number.
#[derive(Clone, Copy, Debug)]
pub enum Stands {
    /// What a constant holds that was computed while the body was checked.
    Value(FnRef),
    /// The local of a further copy of the part of the source that declares it.
    Local(LocalId),
    /// What a `comptime` declaration with an error would give, of which nothing more is said.
    Failed(Reported),
}

pub type Names = Rc<HashMap<LocalId, Stands>>;

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: Kind,
    pub ty: TyId,
    pub span: Span,
}

/// A function with the arguments for its parameters and those of the trait or
/// impl it is in, in the order of `Db::member_args`. For a trait's method,
/// the type that implements it is the first, and the impl is found from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FnRef {
    pub def: DefId,
    pub args: List<Arg>,
}

/// A conversion the source does not write (spec 9.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coercion {
    /// `never` to any type.
    Never,
    /// `T` to `?T` or `T!E`, as the success value.
    Success,
    /// `&[T; N]` to `&[T]`, or the same behind `&mut` or `*own`.
    Slice,
    /// `&T` to `&any(...)`, with a vtable, or the same behind `&mut` or `*own`.
    Object,
    /// `&any(A, B)` to `&any(A)`, or the same behind `&mut` or `*own`.
    Upcast,
    /// A closure with no captures to a function value.
    Function,
    /// An anonymous union to one with more variants.
    Widen,
    /// A reference or a raw pointer to a raw pointer, which may be one that
    /// can be `.none`, or point to `void`.
    Raw,
    /// A value of a pattern type to the type that it is on, or to a pattern type on it with
    /// all of its values, or a pointer to one to a pointer that only reads.
    Pattern,
    /// A type to one of a constraint, which it meets.
    Constraint,
}

#[derive(Clone, Debug)]
pub enum Kind {
    /// It has an error, which is reported.
    Error,
    Int(i128),
    /// The bits of an `f64`.
    Float(u64),
    Str(Symbol),
    /// `c"text"`, without the zero byte that ends it.
    CStr(Symbol),
    Char(char),
    Bool(bool),
    Void,

    Local(LocalId),
    Static(DefId),
    /// A constant, with the arguments as in `FnRef`.
    Const(FnRef),
    /// A parameter known at compile time, used as a value.
    Generic(GenericId),
    Fn(FnRef),
    /// A type as a value.
    Type(TyId),
    /// The description of the type `ty` as the module `from` sees it, a `TypeInfo`.
    TypeInfo {
        ty: TyId,
        from: DefId,
    },
    /// How many bytes into a value of the type `ty` its part of this index is, or
    /// its tag for `None`.
    Offset {
        ty: TyId,
        part: Option<u32>,
    },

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
    /// The place behind a reference, a raw pointer, or a `*own`.
    Deref(Node),
    /// The value inside the optional place, which has one here.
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

    /// The reference to a trait object as one to the type in the expression's
    /// type, or `.none` when the value it points at is of another.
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
    /// `.none` when `base` is, and otherwise `body`, which reads the value as
    /// `OptValue(base)`, as an optional.
    OptChain {
        base: Node,
        body: Node,
    },
    Range {
        start: Option<Node>,
        /// A count to add to `start` when `is_count`.
        end: Option<Node>,
        is_count: bool,
        /// The method of `Add` that a count is added with; `None` for an
        /// addition of the built-in types.
        add: Option<FnRef>,
    },

    Assign {
        place: Node,
        value: Node,
    },
    AssignOp {
        op: BinOp,
        place: Node,
        value: Node,
        /// The method of the operator's trait, which takes the value in the
        /// place and gives the new one; `None` for an operator of the built-in
        /// types.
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
    /// The copies of the body of the `comptime for` `id`, one after the other.
    Copies {
        id: ExprId,
        copies: Vec<Node>,
    },
    Break {
        target: ExprId,
        value: Option<Node>,
    },
    Continue {
        target: ExprId,
    },
    Return(Option<Node>),

    /// `try value`. When there is no success value, `failure` is returned.
    Try {
        value: Node,
        failure: Node,
    },
    /// The error that the value of a `Try`, this node, holds. It is in the
    /// `failure` of that `Try` alone.
    Failure(Node),
    /// `value catch |binding| handler`
    Catch {
        value: Node,
        binding: Option<PatNode>,
        handler: Node,
    },
    /// `value`, whose type is written as `written`, with origins. The types of a
    /// body have none, so only the borrow check reads them.
    Stated {
        value: Node,
        written: TyId,
    },
    /// By its index in `Body::closures`.
    Closure(u32),
    /// An expression that runs at compile time.
    Comptime(Node),
    /// What is decided for each set of arguments, by its index in `Body::varying`.
    Varying(u32),
    /// Whether the type implements what is in `bounds`, a `type(...)`.
    Satisfies {
        ty: TyId,
        bounds: TyId,
    },
    /// What `what` does with types and numbers that the code computes. Each of those is
    /// first among `args`.
    Later {
        what: Later,
        args: Vec<Node>,
    },
    /// An assembly block, with the value or the place that each entry of its list
    /// binds, by the index of the entry.
    Asm {
        block: Rc<Block>,
        binds: Vec<(u32, Node)>,
        /// What its instructions have by its index here, and the types that are the widths
        /// of their accesses.
        values: Vec<AsmGiven>,
        widths: Vec<TyId>,
    },
}

/// What an instruction has that is known only for each set of arguments.
#[derive(Clone, Copy, Debug)]
pub enum AsmGiven {
    /// A number, or a function whose symbol it is.
    Node(Node),
    /// The symbol of this static.
    Static(DefId),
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
    /// A type, where types are matched.
    Type(TyId),
    /// From the first to the second, both included.
    Range(i128, i128),
    /// The fields that have a pattern, by index.
    Struct(Vec<(u32, PatNode)>),
    Union {
        variant: u32,
        /// `None` when only the variant is tested, whatever its payload.
        payload: Option<PatNode>,
    },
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
    /// The closure whose body it is in, by its index.
    pub around: Option<u32>,
    pub moves: bool,
    pub params: Vec<PatNode>,
    /// `None` when its body has an error that kept it from being checked.
    pub body: Option<Node>,
    pub captures: Vec<Capture>,
}

/// An expression whose tree depends on the arguments for the parameters of the body,
/// as a `comptime if` with a condition that does, with what is around it.
#[derive(Clone, Debug)]
pub struct Varying {
    /// Its node, which has the type that is expected of it.
    pub node: Node,
    pub expr: ExprId,
    /// Whether a type is expected of it. It is `void` otherwise.
    pub is_expected: bool,
    /// Whether it is a statement that ends in `;`, so that nothing uses its value.
    pub is_unused: bool,
    pub deciding: Deciding,
    /// The parameters that it depends on, by their places in `Db::member_args`.
    pub on: Vec<u32>,
    pub names: Names,
    pub scopes: Vec<ScopeId>,
    pub in_unsafe: bool,
    pub in_comptime: bool,
    pub in_closure: Option<u32>,
    /// What a `return` in it gives: `None` where there is nothing to return from,
    /// and `Some(None)` in a deferred statement.
    pub around: Option<Option<TyId>>,
    /// The loops that it may leave.
    pub loops: Vec<ExprId>,
}

impl Body {
    /// The parameters that something in it depends on, by their places in
    /// `Db::member_args`, in order.
    pub fn depends_on(&self) -> Vec<u32> {
        let mut on: Vec<u32> = self.varying.iter().flat_map(|varying| &varying.on).copied().collect();
        on.sort_unstable();
        on.dedup();
        on
    }
}

/// What a `Varying` is decided by, which is computed for each set of arguments.
#[derive(Clone, Copy, Debug)]
pub enum Deciding {
    /// The condition of a `comptime if`.
    If(FnRef),
    /// The value that a `comptime match` matches, and the number of its arm.
    Match { matched: FnRef, arm: FnRef },
    /// The items of a `comptime for`.
    For(FnRef),
    /// The arguments themselves: all of the expression is checked with them.
    Again,
}

impl Deciding {
    /// The values that it is decided by.
    pub fn values(&mut self) -> Vec<&mut FnRef> {
        match self {
            Deciding::If(of) | Deciding::For(of) => vec![of],
            Deciding::Match { matched, arm } => vec![matched, arm],
            Deciding::Again => Vec::new(),
        }
    }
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
                Kind::OptValue(base) => self.optional_place(base),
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
            | Kind::CStr(_)
            | Kind::Char(_)
            | Kind::Bool(_)
            | Kind::Void
            | Kind::Local(_)
            | Kind::Static(_)
            | Kind::Const(_)
            | Kind::Generic(_)
            | Kind::Fn(_)
            | Kind::Continue { .. }
            | Kind::Failure(_)
            | Kind::Varying(_)
            | Kind::Type(_)
            | Kind::TypeInfo { .. }
            | Kind::Offset { .. }
            | Kind::Satisfies { .. }
            | Kind::Closure(_) => {}
            Kind::Struct(fields) => fields.iter().for_each(|&(_, node)| f(node)),
            Kind::Asm { binds, values, .. } => {
                binds.iter().for_each(|&(_, node)| f(node));
                for value in values {
                    if let AsmGiven::Node(node) = *value {
                        f(node);
                    }
                }
            }
            Kind::Update { fields, rest } => {
                fields.iter().for_each(|&(_, node)| f(node));
                f(*rest);
            }
            Kind::Union { payload: node, .. } | Kind::Break { value: node, .. } | Kind::Return(node) => {
                node.iter().for_each(|&node| f(node));
            }
            Kind::Array(nodes)
            | Kind::Copies { copies: nodes, .. }
            | Kind::Call { args: nodes, .. }
            | Kind::Later { args: nodes, .. }
            | Kind::Special { args: nodes, .. } => {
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
            | Kind::ObjectCast(node)
            | Kind::ObjectTypeId(node)
            | Kind::Coerce { value: node, .. }
            | Kind::Stated { value: node, .. }
            | Kind::Cast(node)
            | Kind::Loop { body: node, .. }
            | Kind::Comptime(node) => f(*node),
            Kind::Index { base: a, index: b }
            | Kind::Binary { lhs: a, rhs: b, .. }
            | Kind::OptChain { base: a, body: b }
            | Kind::Assign { place: a, value: b }
            | Kind::AssignOp { place: a, value: b, .. }
            | Kind::For { iter: a, body: b, .. }
            | Kind::Try { value: a, failure: b }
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
