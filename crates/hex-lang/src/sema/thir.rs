//! The typed body: what checking one function or constant body
//! learned, kept as tables keyed by the body's AST nodes. The AST keeps its
//! shape; MIR lowering walks it and reads these tables to know each node's
//! type, what each name means, what each call and operator calls, and
//! where values are implicitly converted.
//!
//! Every type here is fully resolved: no inference variable leaves the
//! checker. A type that could not be determined is `TyId::ERROR`, and the
//! error has been reported.
//!
//! Generic arguments of a function are listed in one sequence: those of
//! the impl or trait it belongs to first, then the function's own. For a
//! trait method, the impl is not chosen until MIR knows the concrete
//! types, so the trait method, the `Self` type and the trait's arguments
//! are recorded instead.
//!
//! # Frames
//!
//! A `comptime for` checks its body once per item, and each time the same
//! AST nodes may have different types. So the tables are kept per frame:
//! frame 0 is the body itself, and each iteration of an unrolled
//! `comptime for` is a frame of its own whose parent is the frame the loop
//! is in. A node's entries are in the frame that checked it. A local is
//! recorded in the frame that declares it, so looking one up walks from a
//! frame through its parents.

use std::collections::HashMap;

use super::{
    coerce::Coercion,
    tables::{builtins::Special, casts::Cast, intrinsics::Intrinsic},
    ty::{Arg, GenericId, TraitRef, TyId, Types},
};
use crate::{
    comptime::statics::StaticId,
    diagnostics::Diagnostic,
    mir::instance::ComptimeExpr,
    resolve::{DefId, LocalId},
    syntax::ast::{ExprId, PatId},
};

/// A frame of a typed body: see the module documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FrameId(u32);

impl FrameId {
    /// The body itself, outside every unrolled `comptime for`.
    pub const ROOT: FrameId = FrameId(0);

    pub fn new(index: usize) -> FrameId {
        FrameId(u32::try_from(index).expect("fewer than 2^32 frames"))
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug)]
pub struct TypedBody {
    /// Frame 0 is the body; the rest are iterations of unrolled
    /// `comptime for` loops, in the order they were checked.
    pub frames: Vec<Frame>,
    /// The type of the body's result: a function's return type, or the type
    /// of a constant's value.
    pub value_ty: TyId,
    /// Whether the body holds a `comptime if` or `comptime for` that
    /// depends on generic parameters. Such a region is checked only per
    /// instance (`Db::typed_instance`), and every instance lowers from
    /// that checked copy instead of this one.
    pub per_instance: bool,
    pub diagnostics: Vec<Diagnostic>,
}

/// One frame: see the module documentation.
#[derive(Debug, Default)]
pub struct Frame {
    /// The frame the `comptime for` of this iteration is in; `None` for the
    /// body itself.
    pub parent: Option<FrameId>,
    /// For an iteration, the local the loop's pattern binds and the item's
    /// value; `None` for the body itself and when the pattern is `_`.
    pub item: Option<(LocalId, StaticId)>,
    pub tables: Tables,
}

/// What checking learned about the nodes of one frame.
#[derive(Debug, Default)]
pub struct Tables {
    /// Every expression's own type, before any coercion.
    pub expr_ty: HashMap<ExprId, TyId>,
    /// Expressions whose value is converted where it is used, and the type
    /// it becomes.
    pub coerced: HashMap<ExprId, (Coercion, TyId)>,
    /// Every pattern's type: the type of the value it matches.
    pub pat_ty: HashMap<PatId, TyId>,
    /// How each binding pattern binds: by value, or by reference when a
    /// struct is matched through a reference.
    pub binds: HashMap<PatId, BindMode>,
    /// The type of each local this frame declares.
    pub local_ty: HashMap<LocalId, TyId>,
    /// What each name or path expression used as a value refers to.
    pub values: HashMap<ExprId, Value>,
    /// What each call, method call and overloadable operator calls.
    pub calls: HashMap<ExprId, Callee>,
    /// How a method call passes its receiver, keyed by the call.
    pub receivers: HashMap<ExprId, Receiver>,
    /// Which field each field access reads, and each `@field(x, name)`.
    pub fields: HashMap<ExprId, FieldAccess>,
    /// The operation of each `as` cast.
    pub casts: HashMap<ExprId, Cast>,
    /// What each `for` loop iterates over.
    pub loops: HashMap<ExprId, Iteration>,
    /// What each `comptime` expression, `comptime if` and `comptime for`
    /// does, keyed by the expression after `comptime`: the `if` or `for`
    /// itself, or the expression computed. An `else if` after a
    /// `comptime if` is comptime too and has its own entry.
    pub comptime: HashMap<ExprId, Comptime>,
    /// Each `T is type(...)` test: the type tested and the traits it must
    /// implement.
    pub tests: HashMap<ExprId, IsTest>,
    /// Each call of a builtin the checker types itself (see
    /// `tables::builtins`), and what it needs at lowering.
    pub specials: HashMap<ExprId, SpecialUse>,
}

impl TypedBody {
    /// An empty body, whose value has the error type: what an item without
    /// a body to check gives.
    pub fn empty() -> TypedBody {
        TypedBody {
            frames: vec![Frame::default()],
            value_ty: TyId::ERROR,
            per_instance: false,
            diagnostics: Vec::new(),
        }
    }

    pub fn tables(&self, frame: FrameId) -> &Tables {
        &self.frames[frame.index()].tables
    }

    /// The frame that declares `local`, looking from `frame` through its
    /// parents.
    pub fn local_frame(&self, frame: FrameId, local: LocalId) -> Option<FrameId> {
        let mut at = Some(frame);
        while let Some(current) = at {
            let data = &self.frames[current.index()];
            if data.tables.local_ty.contains_key(&local) {
                return Some(current);
            }
            at = data.parent;
        }
        None
    }

    /// The type of `local` as seen from `frame`.
    pub fn local_ty(&self, frame: FrameId, local: LocalId) -> Option<TyId> {
        let declared = self.local_frame(frame, local)?;
        self.tables(declared).local_ty.get(&local).copied()
    }

    /// The item of the unrolled `comptime for` that binds `local`, as seen
    /// from `frame`, if `local` is such an item.
    pub fn item(&self, frame: FrameId, local: LocalId) -> Option<StaticId> {
        let mut at = Some(frame);
        while let Some(current) = at {
            let data = &self.frames[current.index()];
            if let Some((bound, value)) = data.item
                && bound == local
            {
                return Some(value);
            }
            at = data.parent;
        }
        None
    }

    /// Whether anything recorded depends on a generic parameter: a type,
    /// a callee's generic arguments, or a type or value used as a value.
    pub fn mentions_params(&self, types: &Types) -> bool {
        self.frames.iter().any(|frame| frame.tables.mentions_params(types))
    }
}

impl Tables {
    /// Whether anything recorded in this frame depends on a generic
    /// parameter.
    fn mentions_params(&self, types: &Types) -> bool {
        let arg = |arg: &Arg| match arg {
            Arg::Ty(ty) => types.mentions_params(*ty),
            Arg::Value(value) => value.mentions(&|_| true),
        };
        let types_mention = self.expr_ty.values().any(|&ty| types.mentions_params(ty))
            || self.coerced.values().any(|&(_, ty)| types.mentions_params(ty))
            || self.pat_ty.values().any(|&ty| types.mentions_params(ty));
        let calls_mention = self.calls.values().any(|callee| match callee {
            Callee::Fn { args, .. } | Callee::Intrinsic { args, .. } => args.iter().any(arg),
            Callee::Trait { self_ty, trait_args, args, .. } => {
                types.mentions_params(*self_ty) || trait_args.iter().any(arg) || args.iter().any(arg)
            }
            Callee::Primitive | Callee::Dynamic { .. } | Callee::Value => false,
        });
        let values_mention = self.values.values().any(|value| match value {
            Value::Item(Callee::Fn { args, .. } | Callee::Intrinsic { args, .. }) => args.iter().any(arg),
            Value::Type(ty) | Value::Variant { ty, .. } => types.mentions_params(*ty),
            Value::ConstParam(_) => true,
            _ => false,
        });
        let tests_mention = self
            .tests
            .values()
            .any(|test| types.mentions_params(test.ty) || test.bounds.iter().any(|bound| bound.args.iter().any(arg)));
        types_mention || calls_mention || values_mention || tests_mention
    }
}

impl Default for TypedBody {
    fn default() -> TypedBody {
        TypedBody::empty()
    }
}

/// What a name or path means as a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Local(LocalId),
    /// A function or trait method used as a value or called.
    Item(Callee),
    Const(DefId),
    /// A value generic parameter such as `N` in `fn f<N: int>()`.
    ConstParam(GenericId),
    /// A variant of the enum type `ty`, by position.
    Variant {
        ty: TyId,
        index: u32,
    },
    /// A type written as a value of type `type`, inside code that runs at
    /// compile time.
    Type(TyId),
    /// The item of an unrolled `comptime for`: a value computed at compile
    /// time, read as static data.
    Static(StaticId),
}

/// What a `comptime` region does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Comptime {
    /// `comptime e` or `comptime { ... }`: a value computed at compile
    /// time on its own, and read like a constant. It is computed for each
    /// instance with that instance's arguments.
    Value(ComptimeExpr),
    /// A `comptime if` whose condition was computed: `true` runs the
    /// `then` block, `false` the `else` part, if any. Only that part was
    /// checked.
    If(bool),
    /// A `comptime for`: one frame per item, in order.
    For(Box<[FrameId]>),
    /// A `comptime if` or `comptime for` whose condition or items depend
    /// on generic parameters: nothing inside it was checked here. Each
    /// instance checks it (see `TypedBody::per_instance`).
    Deferred,
}

/// A `T is type(...)` test, decided once `ty` is concrete.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IsTest {
    pub ty: TyId,
    pub bounds: Box<[TraitRef]>,
}

/// A call of a builtin the checker types itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecialUse {
    pub which: Special,
    /// How many references are looked through to reach the value, for
    /// `@tag` and `@tagname`; `@field` keeps its own in `fields`.
    pub derefs: u32,
}

/// What a call or operator calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function item with its generic arguments.
    Fn { def: DefId, args: Box<[Arg]> },
    /// A trait method: the impl is chosen once `self_ty` is concrete.
    /// `args` are the method's own generic arguments.
    Trait {
        method: DefId,
        self_ty: TyId,
        trait_args: Box<[Arg]>,
        args: Box<[Arg]>,
    },
    /// A function marked `#[intrinsic]`, which the compiler supplies.
    Intrinsic { which: Intrinsic, args: Box<[Arg]> },
    /// An operator on primitives, which is one instruction.
    Primitive,
    /// A method of an `any(...)` value, called through its vtable.
    Dynamic { method: DefId },
    /// A value of function or closure type.
    Value,
}

/// How a method call passes its receiver to the method's first parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receiver {
    /// As it is.
    AsIs,
    /// As `&x`.
    Ref,
    /// As `&mut x`.
    RefMut,
    /// As `*x`, a copy of what the reference points at.
    Deref,
}

/// A field read: the field's position, after looking through `derefs`
/// references.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldAccess {
    pub index: u32,
    pub derefs: u32,
    /// Whether the field belongs to a union. A union field reads as `?T`:
    /// the payload when field `index` is the active one, and `null`
    /// otherwise. It is a value, never a place.
    pub union: bool,
}

/// How a binding takes its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindMode {
    Value,
    Ref,
    RefMut,
}

/// What a `for` loop iterates over and what each element is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Iteration {
    /// `a..b`, `a..=b` or `a..` of an integer type or `char`.
    Range,
    /// `[T; N]` by value: each element is moved out.
    Array,
    /// `&[T]`, `&[T; N]` or `&Vec(T)`: each element by reference,
    /// `&mut` when `mutable`.
    Elements { mutable: bool },
}
