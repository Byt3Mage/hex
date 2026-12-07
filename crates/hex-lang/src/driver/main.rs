//! Running a program's `main` on the VM, with the runtime's own functions
//! and the libraries given: the way the `hex` command and the fuzzer run a
//! program.

use hex_runtime::{Config, Output, Runtime, library::Libraries};

use super::{Error, Package};

/// Why `main` did not run to the end.
#[derive(Debug, thiserror::Error)]
pub enum MainError {
    #[error(transparent)]
    Link(#[from] Error),
    #[error(transparent)]
    Run(#[from] hex_runtime::Error),
    #[error("`{0}` has no `pub fn main()` returning `void` or `int`")]
    NoMain(String),
}

/// Links `package` with `libraries` and runs `pub fn main()` of the package
/// named `name` on `state`, giving its result when it returns an `int` and
/// `None` for `void`. What it prints goes to `output`.
pub fn run_main<S>(
    package: &Package,
    name: &str,
    libraries: &Libraries<S>,
    state: &mut S,
    output: Output,
) -> Result<Option<i64>, MainError> {
    let program = package.program();
    let modules = program.link(libraries)?;
    let mut runtime = Runtime::new(modules.view(), Config::default(), &package.shapes, libraries)?;
    runtime.set_output(output);
    if let Ok(main) = runtime.function::<(), i64>(name, "main") {
        return Ok(Some(runtime.call(state, main, ())?));
    }
    match runtime.function::<(), ()>(name, "main") {
        Ok(main) => {
            runtime.call(state, main, ())?;
            Ok(None)
        }
        Err(_) => Err(MainError::NoMain(name.to_string())),
    }
}
