//! Facts about the hex back end kept as rows: the VM operation for each
//! binary operation (`binops`), the code for each intrinsic
//! (`intrinsics`), and the runtime's functions a module imports
//! (`runtime`).

pub mod binops;
pub mod intrinsics;
pub mod runtime;
