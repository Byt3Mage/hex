//! Name resolution, in three steps:
//!
//! 1. `collect` finds every definition of a package, those in blocks
//!    included, and binds each in the scope it is declared in.
//! 2. `imports` resolves the `use` items and binds what they name.
//! 3. `body` resolves the names inside one definition.
//!
//! The first two make a package's `PackageItems`, which the third reads.
//! The rules are chapter 4 of the language definition.
//!
//! # How to add a name built into the compiler
//!
//! Add a row to the `builtins!` table below. The name is then found after
//! the prelude, as `Res::Builtin`, and the type checker gives it a meaning.

mod attrs;
mod body;
mod collect;
mod imports;
#[cfg(test)]
mod tests;

use hex_syntax::{
    ast::{AsmBlock, AsmItem, AsmMem, AsmOperand, AsmValue, Ast, ExprId, Ident, ItemId, PatId},
    fx::HashMap,
    index::IdMap,
    span::Span,
    symbol::Symbol,
};
use thiserror::Error;

pub(crate) use body::resolution;
pub(crate) use collect::{is_name, module_files, package_items};

use crate::{diagnostics::Diagnostic, macros::Mark, source::FileId};

macro_rules! index_id {
    ($($(#[$meta:meta])* $id:ident,)*) => {
        $(
            $(#[$meta])*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
            pub struct $id(u32);

            impl $id {
                pub const fn new(index: usize) -> $id {
                    $id(index as u32)
                }

                pub const fn index(self) -> usize {
                    self.0 as usize
                }
            }

            hex_syntax::idx!($id);
        )*
    };
}

index_id! {
    /// A package of the program.
    PackageId,
    /// A module or an item, of any package.
    DefId,
    /// The names of a module, or of the items of a block.
    ScopeId,
    /// A local binding of one definition.
    LocalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Module,
    Fn,
    Struct,
    Union,
    Trait,
    Impl,
    Const,
    Static,
    /// `extern "C" { ... }`, the parent of what it declares.
    Foreign,
    /// `extern struct Name;`
    ForeignType,
}

/// A module or an item.
#[derive(Clone, Copy, Debug)]
pub struct Def {
    pub kind: DefKind,
    /// `None` only for an impl and an `extern` block.
    pub name: Option<Ident>,
    /// The file it is declared in. A module that is a file is declared by
    /// that file, and one that is a directory by its parent's.
    pub file: FileId,
    /// `None` for a module that is a file or a directory.
    pub item: Option<ItemId>,
    /// The module, trait, impl, `extern` block, or function it is declared in;
    /// `None` for the root module of a package.
    pub parent: Option<DefId>,
    /// The nearest module around it, which is itself for a module.
    pub module: DefId,
    pub package: PackageId,
    pub vis: Vis,
    /// The scope its own names are looked up in, after its parameters: the
    /// block or module it is declared in, or, for a module, its own.
    pub scope: ScopeId,
}

/// Where a name can be used (spec 4.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vis {
    /// Wherever the module it is in can be.
    Pub,
    /// In this module and those nested in it: the declaring module for a
    /// private name, its parent for a `pub(super)` one, and the root of the
    /// package for a `pub(package)` one.
    In(DefId),
}

/// The names of a module's items and imports, or of a block's items.
#[derive(Clone, Debug, Default)]
pub struct Scope {
    /// The scope around a block; `None` for a module.
    pub parent: Option<ScopeId>,
    pub names: HashMap<Symbol, Binding>,
    /// The traits among `names`, for method lookup.
    pub traits: Vec<DefId>,
}

/// What a name in a scope is bound to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub def: DefId,
    /// The visibility of the name, which for an import is the `use`'s.
    pub vis: Vis,
    /// Whose code declares it.
    pub mark: Mark,
}

/// Every definition of one package.
#[derive(Debug)]
pub struct PackageItems {
    /// The root module.
    pub root: DefId,
    /// The packages this one can name, as root modules, and `core` under the
    /// name that what a `quote` stands for gives it.
    pub deps: Vec<(Symbol, DefId)>,
    /// Every definition, modules included, in source order within a file.
    pub defs: Vec<DefId>,
    /// Every file, the root first.
    pub files: Vec<FileId>,
    /// The scope of each block that declares items, by the first of them.
    pub block_scopes: HashMap<(FileId, ItemId), ScopeId>,
    /// The members of each trait, impl, and `extern` block that has any, in
    /// source order.
    pub members: HashMap<DefId, Vec<DefId>>,
    /// Where each `@` call is: the scope that its names are looked up in, and the module.
    pub calls: HashMap<(FileId, ExprId), (ScopeId, DefId)>,
    pub diagnostics: Vec<Diagnostic>,
}

/// What a name in an expression, a type, or a pattern refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Res {
    Def(DefId),
    Local(LocalId),
    /// The `index`th parameter of `owner` known at compile time: those in
    /// its `<...>` or its type parameters, origins counted, then the
    /// comptime parameters of a function.
    Generic {
        owner: DefId,
        index: u32,
    },
    /// `Self` in the struct, union, trait, or impl `owner`.
    SelfType(DefId),
    Builtin(Builtin),
}

/// What a single name in a pattern does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatRes {
    Binding(LocalId),
    /// It stands for what it names: a constant, a type, or a parameter that is known
    /// at compile time.
    Named(Res),
}

/// What an origin is named after.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OriginRes {
    Static,
    /// An origin parameter, numbered as in `Res::Generic`.
    Generic {
        owner: DefId,
        index: u32,
    },
    /// A parameter of the function or of a closure in it.
    Param(LocalId),
    /// The `index`th parameter of the function type `ty`.
    FnTypeParam {
        ty: ExprId,
        index: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Ident,
    pub mutable: bool,
    /// The pattern that binds it.
    pub pat: PatId,
    /// The innermost closure around the binding. A use of the local in any
    /// other closure captures it.
    pub closure: Option<ExprId>,
    /// Whether it is a parameter declared by a plain name, which an origin
    /// may start with (spec 10.8.2).
    pub is_param: bool,
}

/// The names inside one definition. The tables are keyed by the nodes of the
/// definition's file.
#[derive(Clone, Debug, Default)]
pub struct Resolution {
    /// Every name, and every path that names an item through modules. A path
    /// that goes on from a type, such as `T::Output`, has only the part up
    /// to the type here, and the type checker resolves the rest. Every
    /// `@name(...)` is here too.
    ///
    /// An operand in assembly may be missing with no error, because it may
    /// name a register or a label, which only a later stage can tell. A stage
    /// that needs the value of one reports it.
    pub names: IdMap<ExprId, Res>,
    /// Every single name in a pattern, and the name after a `..`.
    pub pats: IdMap<PatId, PatRes>,
    /// Every origin, by where its name starts.
    pub origins: HashMap<u32, OriginRes>,
    pub locals: Vec<Local>,
    /// The loop that each `break` and `continue` refers to.
    pub jumps: HashMap<ExprId, ExprId>,
    /// For the callee `x.f` of a method call, the free function `f` in scope
    /// there, which the error may suggest when no method fits (spec 9.8.2).
    pub method_fns: HashMap<ExprId, DefId>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Declares `Builtin` with its names.
macro_rules! builtins {
    ($($variant:ident => $name:literal,)*) => {
        /// A name with no declaration in `core`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Builtin {
            $($variant,)*
            /// `iN` or `uN`, with `bits` from 1 to 64 (spec 5.1.11).
            Int { signed: bool, bits: u8 },
        }

        impl Builtin {
            pub fn from_name(name: &str) -> Option<Builtin> {
                match name {
                    $($name => Some(Builtin::$variant),)*
                    _ => Builtin::int(name),
                }
            }
        }
    };
}

builtins! {
    Bool   => "bool",
    Char   => "char",
    Void   => "void",
    Never  => "never",
    Isize  => "isize",
    Usize  => "usize",
    F32    => "f32",
    F64    => "f64",
    Str    => "str",
    Any    => "any",
    Some   => "some",
    Simd   => "simd",
    Module => "module",
}

impl Builtin {
    /// The integer type `iN` or `uN`. `N` is written without leading zeros.
    fn int(name: &str) -> Option<Builtin> {
        let (signed, digits) = match name.split_at_checked(1)? {
            ("i", digits) => (true, digits),
            ("u", digits) => (false, digits),
            _ => return None,
        };
        let plain = digits.bytes().all(|b| b.is_ascii_digit()) && !digits.starts_with('0');
        let bits: u8 = digits.parse().ok().filter(|bits| plain && (1..=64).contains(bits))?;
        Some(Builtin::Int { signed, bits })
    }
}

fn args(count: usize) -> &'static str {
    if count == 1 { "argument" } else { "arguments" }
}

/// Every number from `least` to `most`
fn counts(least: usize, most: usize) -> String {
    match most - least {
        0 => most.to_string(),
        1 => format!("{least} or {most}"),
        _ => format!("{least} to {most}"),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResolveErrorKind {
    // Modules and items.
    #[error("the root file of package `{package}` cannot be read from `{path}`")]
    PackageRootNotFound { package: String, path: String },
    #[error("the module file `{path}` cannot be read as UTF-8 text")]
    UnreadableModule { path: String },
    #[error("`{name}` cannot name a module: a module's name is an identifier that is not a keyword")]
    BadModuleName { name: String },
    #[error("`{name}` is defined more than once in this scope")]
    Duplicate { name: String },
    #[error("`{name}` is the name of a dependency, so no item or import of this package may have it")]
    DependencyName { name: String },
    #[error("`{what}` is only allowed at module level")]
    ModuleLevelOnly { what: &'static str },
    #[error("`pub(super)` in the root module, which has no parent")]
    PubSuperAtRoot,
    #[error("{what} takes no `pub`")]
    VisibilityHere { what: &'static str },
    #[error("a function has a body, unless it is in a trait or an `extern` block, or the compiler supplies it")]
    NoBody,

    // Attributes.
    #[error("there is no attribute `{name}`")]
    UnknownAttr { name: String },
    #[error("`{name}` goes on {on}")]
    AttrHere { name: String, on: &'static str },
    #[error("`{name}` is written {form}")]
    AttrArgs { name: String, form: &'static str },
    #[error("`{name}` makes a promise the compiler cannot check, so it is written `#[unsafe({form})]`")]
    AttrNeedsUnsafe { name: String, form: String },
    #[error("`{name}` promises nothing, so it takes no `unsafe`")]
    AttrNoUnsafe { name: String },
    #[error("only `core` may use `{name}`")]
    AttrInCore { name: String },
    #[error("`at_caller` goes on a function with a body, as that of an impl")]
    AtCallerNoBody,
    #[error("`at_caller` cannot go on {what}, which is called from outside of Hexlang")]
    AtCallerOutside { what: &'static str },
    #[error("`config` goes on a constant of a module, without parameters, so that a build can name it")]
    ConfigHere,
    #[error("there is no processor feature `{name}`")]
    NoFeature { name: String },
    #[error("`{name}` decides how floats are given to functions, so it is for a whole program, which `--cpu` says")]
    WholeFeature { name: String },
    #[error("`target_feature` cannot go on {why}")]
    FeaturesHere { why: &'static str },

    // Paths.
    #[error("cannot find `{name}` in this scope")]
    UnresolvedName { name: String },
    #[error("`{name}` is from the function around this item, and an item in a function sees only other items")]
    FromFunctionAround { name: String },
    #[error("cannot find the macro `{name}`")]
    UnresolvedMacro { name: String },

    // Macros.
    #[error("`{name}` is made by a macro, and the code of a macro of the same package can only use what is written")]
    Generated { name: String },
    #[error("the code of a macro used another `{name}` before this one was made")]
    MeantOther { name: String },
    #[error("the call of `@{name}` is in the code of a macro that has to run before it")]
    NotRun { name: String },
    #[error("`@{name}` cannot be run")]
    MacroFailed { name: String },
    #[error("`@{name}` is called again and again in what macros give")]
    MacroDepth { name: String },
    #[error("`@{name}` gives nothing, and something has to be here")]
    GaveNothing { name: String },
    #[error("`{name}` takes a `{what}` twice, and a call has only one")]
    MacroTakesTwo { name: String, what: &'static str },
    #[error("`@{name}` takes what is in braces after it, as in `@{name}(...) {{ ... }}`")]
    NeedsSource { name: String },
    #[error("`@{name}` takes nothing in braces")]
    TakesNoSource { name: String },
    #[error("`@{name}` takes a declaration, so it stands above one, without a `;`")]
    NeedsItem { name: String },
    #[error("`@{name}` takes no declaration, so it ends with a `;`")]
    TakesNoItem { name: String },
    #[error("`@{name}` takes {} {} in parentheses, and {given} {} given", counts(*.least, *.most), args(*.most), if *.given == 1 { "is" } else { "are" })]
    MacroArgs {
        name: String,
        least: usize,
        most: usize,
        given: usize,
    },
    #[error("`{name}` takes an argument that a call may leave out, and after it one that it may not")]
    MacroOptional { name: String },
    #[error("this argument is a `Text`, which is written as a string literal")]
    NoText,

    #[error("`{name}` is a plain function, which is called without `@`")]
    PlainFn { name: String },
    #[error("cannot find `{name}` in module `{module}`")]
    NotInModule { name: String, module: String },
    #[error("`{name}` is private")]
    Private { name: String },
    #[error("`{name}` is not a module, and `use` goes through modules only")]
    NotAModule { name: String },
    #[error("`{name}` only starts a path")]
    PathRootInside { name: String },
    #[error("the root module has no parent for `super` to name")]
    SuperAtRoot,
    #[error("a `use` of `{name}` alone needs a name: write `use {name} as name;`")]
    UseNeedsAlias { name: String },

    // Inside a definition.
    #[error("`{name}` is bound more than once in the same pattern or parameter list")]
    DuplicateBinding { name: String },
    #[error("`{name}` is not bound in every alternative of this pattern")]
    OrPatternMismatch { name: String },
    #[error("a comptime parameter must be a plain name")]
    ComptimeParamPattern,
    #[error("`Self` is only available inside a type, trait, or impl")]
    SelfOutsideType,
    #[error("`'static` is the origin of static data, and cannot be declared")]
    StaticOriginDeclared,
    #[error("cannot find the origin `{name}`: it is an origin parameter, or `'` and the name of a parameter")]
    UnresolvedOrigin { name: String },
    #[error("an origin names a parameter declared by a plain name at run time, and `{name}` is not one")]
    OriginNotParam { name: String },
    #[error("the origin parameter `'{name}` and the parameter `{name}` would name one origin; rename either")]
    SharedOriginName { name: String },
    #[error("there is no loop named `{name}` around this")]
    UnresolvedLabel { name: String },
    #[error("`{jump}` outside of a loop")]
    JumpOutsideLoop { jump: &'static str },
    #[error("`{jump}` cannot leave {what}")]
    JumpOutOf { jump: &'static str, what: &'static str },
}

/// A keyword that starts a path. The parser gives it as an identifier
/// spelled like the keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PathRoot {
    Package,
    Super,
}

impl PathRoot {
    pub(crate) fn from_text(text: &str) -> Option<PathRoot> {
        match text {
            "package" => Some(PathRoot::Package),
            "super" => Some(PathRoot::Super),
            _ => None,
        }
    }
}

/// The expressions bound to registers before an assembly block.
fn asm_bindings<'a>(ast: &'a Ast, asm: &AsmBlock) -> impl Iterator<Item = ExprId> + 'a {
    ast.list(asm.binds).iter().filter_map(|bind| match bind.value {
        AsmValue::In(value) | AsmValue::Out(value) => Some(value),
        AsmValue::Changed => None,
    })
}

/// Calls `f` with every expression among the operands of an assembly block.
fn for_each_asm_operand(ast: &Ast, asm: &AsmBlock, mut f: impl FnMut(ExprId)) {
    for item in ast.list(asm.items) {
        let AsmItem::Inst { operands, .. } = item else { continue };
        for operand in ast.list(*operands) {
            match *operand {
                AsmOperand::Expr(expr)
                | AsmOperand::Writeback(expr)
                | AsmOperand::Modified { amount: expr, .. }
                | AsmOperand::Masked { reg: expr, .. } => f(expr),
                AsmOperand::Mem(AsmMem { address, width, .. }) => {
                    f(address);
                    width.into_iter().for_each(&mut f);
                }
                AsmOperand::RegList { regs, lane, .. } => {
                    ast.list(regs).iter().copied().for_each(&mut f);
                    lane.into_iter().for_each(&mut f);
                }
                AsmOperand::Rounding(_) => {}
            }
        }
    }
}

/// A resolution error in `file`.
pub(crate) fn error(file: FileId, span: Span, kind: ResolveErrorKind) -> Diagnostic {
    Diagnostic::resolve(file, span, kind)
}
