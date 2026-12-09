//! Why linking fails.

use alloc::string::String;

use hex_vm::VerifyError;

#[derive(Debug, thiserror::Error)]
pub enum LinkError {
    /// The unit `module` names a shape in its table before the shape is
    /// defined, or its table does not start with `Leaf`.
    #[error("module `{module}` has a malformed shape table")]
    MalformedShapes { module: String },
    /// The unit `module` lists a shape site at `at` that is no
    /// `load_shape` of one of its shapes.
    #[error("module `{module}` names a shape at {at}, where no shape is loaded")]
    MalformedSite { module: String, at: u32 },
    /// A unit lists one shape load twice among the places linking rewrites.
    #[error("module `{module}` lists the shape load at {at} twice")]
    RepeatedSite { module: String, at: u32 },
    /// The units' shapes, merged, take more ids than a shape id holds.
    #[error("the program's modules need more than 65536 shapes")]
    TooManyShapes,
    /// Two different types have the same type id, so a cast could not
    /// tell them apart.
    #[error("the types `{first}` and `{second}` have the same type id")]
    TypeIdCollision { first: String, second: String },
    /// A module failed verification.
    #[error("module `{module}` failed verification: {error}")]
    Verify { module: String, error: VerifyError },
    /// The bindings provide no `#[native]`, `#[syscall]` or `#[resource]`
    /// item `path`.
    #[error("`{path}` is declared `#[{kind}]`, but no installed library provides it")]
    NotProvided { kind: &'static str, path: String },
    /// The bindings provide `path` with other types than its declaration's.
    #[error("`{path}` is declared `#[{kind}]` with other types than its library provides")]
    Mismatched { kind: &'static str, path: String },
    /// The bindings make `path` a resource, but no unit declares it.
    #[error("a library makes `{0}` a resource, but no package declares it `#[resource]`")]
    Undeclared(String),
    /// An import has no export of its name and signature, or the modules
    /// cannot be linked for another reason the VM gives.
    #[error("linking failed: {0}")]
    Link(#[from] hex_vm::Error),
}
