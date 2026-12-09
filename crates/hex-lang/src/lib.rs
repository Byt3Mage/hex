//! The Hexlang compiler front end. Source files are lexed and parsed per
//! file (`syntax`), names are collected and resolved per package
//! (`resolve`), bodies are type-checked (`sema`) into typed trees
//! (`sema::thir`) with their sugar expanded, and the trees are lowered to
//! the monomorphic `mir`, the boundary to the back ends, which
//! lay values out in memory as `layout` says. `codegen` is the hex back
//! end: it turns a package's MIR into one hex-vm module, in a
//! `hex_link::Unit` with its own shape table, and `driver` compiles every
//! package of a program into units for `hex_link` to join. Every step is a memoized query on `db::Db`, built on
//! the small query engine in `query`. Tables keyed by ids are vectors
//! indexed by them (`index`), lists of nodes and ids live in arenas
//! (`list`), sets of small numbers are bit sets (`bits`), and every hash
//! table uses the Fx hash (`fx`). Problems from every pass are reported as
//! `diagnostics::Diagnostic`s. Recursive passes grow the stack as a
//! program's nesting needs (`stack`).
//!
//! `core`, the package every package depends on, is Hexlang source laid
//! out as a package in `packages/` beside `src/`: `packages/core.hxl` and
//! the modules in `packages/core/`. The compiler carries it inside itself
//! (`db`), so paths such as `core/runtime.hxl` below are under `packages/`.
//!
//! The stages call upward only through `db::Db`: type checking reaches the
//! interpreter and MIR instances, and layout reaches field types, through
//! the methods in the last `impl Db` block, so each such dependency is in
//! one place.
//!
//! # Where to change what
//!
//! Each place named here has a "How to" section in its module doc with the
//! steps. Most extensions are a row in a table; the compiler's own errors
//! then point at every other place that needs a case.
//!
//! | To add | Start at |
//! |---|---|
//! | syntax: a new expression, pattern, statement or item | `syntax::parser` |
//! | a binary, prefix or compound-assignment operator | `syntax::parser::ops`, then `sema::tables::operators` and `codegen::tables::binops` |
//! | an expression kind's children for walkers | `syntax::visit` |
//! | syntax that means the same as existing code | `sema::thir`, then `sema::check` |
//! | a new operation in bodies (a typed-tree node) | `sema::thir`, then `mir::lower` |
//! | a parse, name, type, MIR, comptime or codegen error | `syntax::parser`, `sema::errors`, `mir::errors`, `comptime::errors`, `codegen::errors` |
//! | a primitive type | `sema::ty`, then `layout::tables::prims` |
//! | a cast | `sema::tables::casts` |
//! | a core trait the compiler implements itself | `sema::tables::auto` |
//! | an attribute | `sema::tables::attributes` |
//! | an intrinsic | `sema::tables::intrinsics` |
//! | a rule for which calls the VM back end inlines | `mir::inline` |
//! | an rvalue's places for passes that rewrite them | `mir::visit` |
//! | a builtin the checker types itself (`@field`, `@typeof`) | `sema::tables::builtins` |
//! | a form of type that a constant with parameters may stand for transparently | `sema::alias` |
//! | a field or variant of `TypeInfo` | `reflect` |
//! | a trap | `sema::tables::traps` |
//! | compiler-written trait methods (`==`, `cmp`) for a built-in shape | `mir::glue` |
//! | a kind of layout shape | `layout::shape` |
//! | a native or syscall of the runtime's own | `core/runtime.hxl` and `hex_runtime::builtins` |
//! | a diagnostic kind | `diagnostics` |

pub mod bits;
pub mod codegen;
pub mod comptime;
pub mod db;
pub mod diagnostics;
pub mod driver;
pub mod fx;
pub mod index;
pub mod lang;
pub mod layout;
pub mod list;
pub mod mir;
pub mod query;
pub mod reflect;
pub mod resolve;
pub mod sema;
pub mod source;
pub mod stack;
pub mod syntax;
