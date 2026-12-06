//! Running a program's `main` on the VM, with no host functions: the way
//! the `hex` command and the fuzzer run a program.

use hex_runtime::{Config, Output, Runtime, host::HostModule};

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

/// Links `package` and runs `pub fn main()` of the package named `name`,
/// giving its result when it returns an `int` and `None` for `void`. What
/// it prints goes to `output`.
pub fn run_main(package: &Package, name: &str, output: Output) -> Result<Option<i64>, MainError> {
    let program = package.program();
    let modules = program.link(&[])?;
    let host = HostModule::<()>::new();
    let mut runtime = Runtime::new(modules.view(), Config::default(), &package.shapes, &host)?;
    runtime.set_output(output);
    if let Ok(main) = runtime.function::<(), i64>(name, "main") {
        return Ok(Some(runtime.call(&mut (), main, ())?));
    }
    match runtime.function::<(), ()>(name, "main") {
        Ok(main) => {
            runtime.call(&mut (), main, ())?;
            Ok(None)
        }
        Err(_) => Err(MainError::NoMain(name.to_string())),
    }
}
