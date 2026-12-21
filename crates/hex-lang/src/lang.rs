//! The items of `core` the compiler names itself: the traits behind
//! operators, coercions, calls, loops and `try`, their methods and
//! associated types, and the functions compiled code calls. They are found
//! once, when the database is made (`Db::new`), and a `core` that lacks
//! one is refused there with an internal error, so every use after that is
//! a field read that cannot fail.
//!
//! # How to add an item
//!
//! Add a field to `LangItems` (or a member to the struct of its trait),
//! and find it in `LangItems::resolve` with `Finder::root` for an item
//! bound at the root of `core`, or `Finder::member` for an item declared
//! inside a trait.

use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    sema::items::{self, AdtKind},
};

/// A trait with the method a use of it calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraitWithMethod {
    pub def: DefId,
    pub method: DefId,
}

/// A trait with its method and the associated type its method gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraitWithOutput {
    pub def: DefId,
    pub method: DefId,
    pub output: DefId,
}

/// `Try`: its method, and its two associated types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TryTrait {
    pub def: DefId,
    pub branch: DefId,
    pub output: DefId,
    pub residual: DefId,
}

/// A variant of `Ordering`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    Less,
    Equal,
    Greater,
}

/// The enum `Ordering`, with the value of each variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ordering {
    pub def: DefId,
    less: i128,
    equal: i128,
    greater: i128,
}

impl Ordering {
    /// The value of the variant `order`.
    pub fn value(&self, order: Order) -> i128 {
        match order {
            Order::Less => self.less,
            Order::Equal => self.equal,
            Order::Greater => self.greater,
        }
    }
}

/// The union `ControlFlow` that `Try::branch` gives, with the positions of
/// its two variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlFlow {
    pub def: DefId,
    /// The variant holding the value `try` goes on with.
    pub proceed: u32,
    /// The variant holding the residual `try` returns.
    pub exit: u32,
}

/// The range structs, which range expressions build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ranges {
    /// `a..b`
    pub range: DefId,
    /// `a..=b`
    pub inclusive: DefId,
    /// `a..`
    pub from: DefId,
    /// `..b`
    pub to: DefId,
    /// `..=b`
    pub to_inclusive: DefId,
    /// `..`
    pub full: DefId,
}

/// A trait an operator calls (see `sema::tables::operators`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpTrait {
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
    Ord,
    Neg,
    BitNot,
}

impl OpTrait {
    pub const ALL: [OpTrait; 14] = [
        OpTrait::Add,
        OpTrait::Sub,
        OpTrait::Mul,
        OpTrait::Div,
        OpTrait::Rem,
        OpTrait::BitAnd,
        OpTrait::BitOr,
        OpTrait::BitXor,
        OpTrait::Shl,
        OpTrait::Shr,
        OpTrait::Eq,
        OpTrait::Ord,
        OpTrait::Neg,
        OpTrait::BitNot,
    ];

    /// The trait's name at the root of `core`, and its method's name.
    pub fn names(self) -> (&'static str, &'static str) {
        match self {
            OpTrait::Add => ("Add", "add"),
            OpTrait::Sub => ("Sub", "sub"),
            OpTrait::Mul => ("Mul", "mul"),
            OpTrait::Div => ("Div", "div"),
            OpTrait::Rem => ("Rem", "rem"),
            OpTrait::BitAnd => ("BitAnd", "bit_and"),
            OpTrait::BitOr => ("BitOr", "bit_or"),
            OpTrait::BitXor => ("BitXor", "bit_xor"),
            OpTrait::Shl => ("Shl", "shl"),
            OpTrait::Shr => ("Shr", "shr"),
            OpTrait::Eq => ("Eq", "eq"),
            OpTrait::Ord => ("Ord", "cmp"),
            OpTrait::Neg => ("Neg", "neg"),
            OpTrait::BitNot => ("BitNot", "bit_not"),
        }
    }

    /// Whether the trait gives its result as an associated `Output`; a
    /// comparison gives `bool` or an `Ordering` instead.
    pub fn has_output(self) -> bool {
        !matches!(self, OpTrait::Eq | OpTrait::Ord)
    }

    fn index(self) -> usize {
        self as usize
    }
}

/// An operator trait: the trait, its method, and its `Output` when it has
/// one (`OpTrait::has_output`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorTrait {
    pub def: DefId,
    pub method: DefId,
    pub output: Option<DefId>,
}

/// The items of `core` the compiler names (see the module doc).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LangItems {
    pub copy: DefId,
    pub move_: DefId,
    /// `Deref`, with `deref` and `Target`.
    pub deref: TraitWithOutput,
    /// `DerefMut`, with `deref_mut`.
    pub deref_mut: TraitWithMethod,
    /// `Call`, with `call` and `Output`.
    pub call: TraitWithOutput,
    /// `Index`, with `index` and `Output`.
    pub index: TraitWithOutput,
    /// `IndexMut`, with `index_mut`.
    pub index_mut: TraitWithMethod,
    /// `Iterator`, with `next` and `Item`.
    pub iterator: TraitWithOutput,
    /// `IntoIterator`, with `into_iter` and `IntoIter`.
    pub into_iterator: TraitWithOutput,
    /// `Iterable`, with `iter` and `Iter`.
    pub iterable: TraitWithOutput,
    /// `IterableMut`, with `iter_mut` and `IterMut`.
    pub iterable_mut: TraitWithOutput,
    pub try_: TryTrait,
    pub from_residual: TraitWithMethod,
    /// `Empty`, with `empty`, which the compiler implements for anonymous
    /// structs (`sema::tables::auto`).
    pub empty: TraitWithMethod,
    /// `From`, with `from`, which the compiler implements for every type
    /// from itself (`sema::traits::identity_from`).
    pub from: TraitWithMethod,
    pub control_flow: ControlFlow,
    pub ordering: Ordering,
    pub ranges: Ranges,
    /// The reflection types: what `@typeinfo` describes a type with, a
    /// `Field` of a description, which `@offsetof` takes, what `@layout`
    /// gives, what `@typeid` gives, the trait a user attribute's value
    /// implements, with what a description lists each one as, and what
    /// `@decls` lists.
    pub type_info: DefId,
    pub reflect_field: DefId,
    pub layout: DefId,
    pub type_id: DefId,
    pub attribute: DefId,
    pub attr: DefId,
    pub decl: DefId,
    /// The runtime functions compiled code calls.
    pub gc_alloc: DefId,
    pub gc_alloc_array: DefId,
    pub gc_collect: DefId,
    pub gc_barrier_range: DefId,
    /// The function that hashes the types the compiler implements `Hash`
    /// for (`sema::tables::auto`).
    pub hash_builtin: DefId,
    operators: [OperatorTrait; OpTrait::ALL.len()],
}

impl LangItems {
    /// The items before `resolve` finds them: each is `core`'s root
    /// module. Only `Db::new` holds these, and only until it resolves
    /// them; it never gives out a database that still does.
    pub(crate) fn unresolved(root: DefId) -> LangItems {
        let with_output = TraitWithOutput { def: root, method: root, output: root };
        let with_method = TraitWithMethod { def: root, method: root };
        LangItems {
            copy: root,
            move_: root,
            deref: with_output,
            deref_mut: with_method,
            call: with_output,
            index: with_output,
            index_mut: with_method,
            iterator: with_output,
            into_iterator: with_output,
            iterable: with_output,
            iterable_mut: with_output,
            try_: TryTrait {
                def: root,
                branch: root,
                output: root,
                residual: root,
            },
            from_residual: TraitWithMethod { def: root, method: root },
            empty: with_method,
            from: with_method,
            control_flow: ControlFlow { def: root, proceed: 0, exit: 0 },
            ordering: Ordering { def: root, less: 0, equal: 0, greater: 0 },
            ranges: Ranges {
                range: root,
                inclusive: root,
                from: root,
                to: root,
                to_inclusive: root,
                full: root,
            },
            type_info: root,
            reflect_field: root,
            layout: root,
            type_id: root,
            attribute: root,
            attr: root,
            decl: root,
            gc_alloc: root,
            gc_alloc_array: root,
            gc_collect: root,
            gc_barrier_range: root,
            hash_builtin: root,
            operators: [OperatorTrait { def: root, method: root, output: None }; OpTrait::ALL.len()],
        }
    }

    /// Finds every item in `db`'s `core`, or gives an internal error for
    /// each one `core` lacks.
    pub(crate) fn resolve(db: &mut Db) -> Result<LangItems, Vec<Diagnostic>> {
        let mut find = Finder { db, missing: Vec::new() };
        let deref = find.root("Deref");
        let call = find.root("Call");
        let index = find.root("Index");
        let iterator = find.root("Iterator");
        let try_def = find.root("Try");
        let from_residual = find.root("FromResidual");
        let mut operators = [OperatorTrait { def: deref, method: deref, output: None }; OpTrait::ALL.len()];
        for op in OpTrait::ALL {
            let (name, method) = op.names();
            let def = find.root(name);
            let method = find.member(def, method, DefKind::Fn);
            let output = op.has_output().then(|| find.member(def, "Output", DefKind::Const));
            operators[op.index()] = OperatorTrait { def, method, output };
        }
        let items = LangItems {
            copy: find.root("Copy"),
            move_: find.root("Move"),
            deref: TraitWithOutput {
                def: deref,
                method: find.member(deref, "deref", DefKind::Fn),
                output: find.member(deref, "Target", DefKind::Const),
            },
            deref_mut: find.with_method("DerefMut", "deref_mut"),
            call: TraitWithOutput {
                def: call,
                method: find.member(call, "call", DefKind::Fn),
                output: find.member(call, "Output", DefKind::Const),
            },
            index: TraitWithOutput {
                def: index,
                method: find.member(index, "index", DefKind::Fn),
                output: find.member(index, "Output", DefKind::Const),
            },
            index_mut: find.with_method("IndexMut", "index_mut"),
            iterator: TraitWithOutput {
                def: iterator,
                method: find.member(iterator, "next", DefKind::Fn),
                output: find.member(iterator, "Item", DefKind::Const),
            },
            into_iterator: find.with_output("IntoIterator", "into_iter", "IntoIter"),
            iterable: find.with_output("Iterable", "iter", "Iter"),
            iterable_mut: find.with_output("IterableMut", "iter_mut", "IterMut"),
            try_: TryTrait {
                def: try_def,
                branch: find.member(try_def, "branch", DefKind::Fn),
                output: find.member(try_def, "Output", DefKind::Const),
                residual: find.member(try_def, "Residual", DefKind::Const),
            },
            from_residual: TraitWithMethod {
                def: from_residual,
                method: find.member(from_residual, "from_residual", DefKind::Fn),
            },
            empty: find.with_method("Empty", "empty"),
            from: find.with_method("From", "from"),
            control_flow: find.control_flow(),
            ordering: find.ordering(),
            ranges: Ranges {
                range: find.root("Range"),
                inclusive: find.root("RangeInclusive"),
                from: find.root("RangeFrom"),
                to: find.root("RangeTo"),
                to_inclusive: find.root("RangeToInclusive"),
                full: find.root("RangeFull"),
            },
            type_info: find.root("TypeInfo"),
            reflect_field: find.root("Field"),
            layout: find.root("Layout"),
            type_id: find.root("TypeId"),
            attribute: find.root("Attribute"),
            attr: find.root("Attr"),
            decl: find.root("Decl"),
            gc_alloc: find.root("gc_alloc"),
            gc_alloc_array: find.root("gc_alloc_array"),
            gc_collect: find.root("gc_collect"),
            gc_barrier_range: find.root("gc_barrier_range"),
            hash_builtin: find.root("hash_builtin"),
            operators,
        };
        match find.missing.is_empty() {
            true => Ok(items),
            false => Err(find.missing),
        }
    }

    /// The trait behind an operator.
    pub fn operator(&self, op: OpTrait) -> OperatorTrait {
        self.operators[op.index()]
    }
}

/// Looks items up in `core`, noting each one it lacks. A missing item is
/// given as `core`'s root module, which nothing uses: `resolve` refuses
/// the whole set then.
struct Finder<'a> {
    db: &'a mut Db,
    missing: Vec<Diagnostic>,
}

impl Finder<'_> {
    /// The item bound at the root of `core` as `name`, public or not.
    fn root(&mut self, name: &'static str) -> DefId {
        match self.db.core_root(name) {
            Some(def) => def,
            None => self.missing(),
        }
    }

    /// The item `name` of kind `kind` declared in the trait `owner`.
    fn member(&mut self, owner: DefId, name: &'static str, kind: DefKind) -> DefId {
        let symbol = self.db.interner.intern(name);
        match items::child_named(self.db, owner, symbol, kind) {
            Some(def) => def,
            None => self.missing(),
        }
    }

    /// The trait `name` at the root of `core`, with its method `method`.
    fn with_method(&mut self, name: &'static str, method: &'static str) -> TraitWithMethod {
        let def = self.root(name);
        TraitWithMethod { def, method: self.member(def, method, DefKind::Fn) }
    }

    /// The trait `name` at the root of `core`, with its method `method`
    /// and its associated type `output`.
    fn with_output(&mut self, name: &'static str, method: &'static str, output: &'static str) -> TraitWithOutput {
        let def = self.root(name);
        TraitWithOutput {
            def,
            method: self.member(def, method, DefKind::Fn),
            output: self.member(def, output, DefKind::Const),
        }
    }

    /// The union `ControlFlow`, with the positions of `proceed` and `exit`.
    fn control_flow(&mut self) -> ControlFlow {
        let def = self.root("ControlFlow");
        let fields = match &self.db.adt(def).kind {
            AdtKind::Union(fields) => fields.clone(),
            _ => Vec::new(),
        };
        let mut position = |name: &str| {
            let symbol = self.db.interner.intern(name);
            let field = crate::sema::ty::Field::Named(symbol);
            match fields.iter().position(|&(found, _)| found == field) {
                Some(position) => position as u32,
                None => {
                    let _ = self.missing();
                    0
                }
            }
        };
        let (proceed, exit) = (position("proceed"), position("exit"));
        // `try` tests for `proceed` and takes anything else as `exit`.
        if fields.len() != 2 {
            let _ = self.missing();
        }
        ControlFlow { def, proceed, exit }
    }

    /// The enum `Ordering`, with the values of `Less`, `Equal` and
    /// `Greater`.
    fn ordering(&mut self) -> Ordering {
        let def = self.root("Ordering");
        let variants = match &self.db.adt(def).kind {
            AdtKind::Enum { variants, .. } => variants.clone(),
            _ => Vec::new(),
        };
        let mut value = |name: &str| {
            let symbol = self.db.interner.intern(name);
            match variants.iter().find(|(variant, _)| *variant == symbol) {
                Some(&(_, value)) => value,
                None => {
                    let _ = self.missing();
                    0
                }
            }
        };
        let (less, equal, greater) = (value("Less"), value("Equal"), value("Greater"));
        Ordering { def, less, equal, greater }
    }

    fn missing(&mut self) -> DefId {
        self.missing
            .push(Diagnostic::internal(None, "`core` lacks an item the compiler names"));
        let core = self.db.core_package();
        self.db.package_items(core).root
    }
}
