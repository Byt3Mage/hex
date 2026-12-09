//! Running a program's `main` on the VM, with the runtime's own functions
//! and the libraries given: the way the `hex` command and the fuzzer run a
//! program.

use hex_link::{Image, LinkError};
use hex_runtime::{Config, Runtime, State, library::Libraries};

/// Why `main` did not run to the end.
#[derive(Debug, thiserror::Error)]
pub enum MainError {
    #[error(transparent)]
    Link(#[from] LinkError),
    #[error(transparent)]
    Run(#[from] hex_runtime::Error),
    #[error("`{0}` has no `pub fn main()` returning `void` or `int`")]
    NoMain(String),
}

/// Links `image` with `libraries` and runs `pub fn main()` of the package
/// named `name` on `state`, giving its result when it returns an `int` and
/// `None` for `void`. What it prints goes to the state's output. The
/// state's handlers never suspend, so the run always finishes.
pub fn run_main<S: State<Suspend = !>>(
    image: &Image,
    name: &str,
    libraries: &Libraries<S>,
    state: &mut S,
) -> Result<Option<i64>, MainError> {
    let program = image.program();
    let modules = program.link(libraries)?;
    let mut runtime = Runtime::new(modules.view(), Config::default(), image.shapes(), libraries)?;
    if let Ok(main) = runtime.function::<(), i64>(name, "main") {
        return Ok(Some(runtime.call(state, main, ())?.value()));
    }
    match runtime.function::<(), ()>(name, "main") {
        Ok(main) => {
            runtime.call(state, main, ())?.value();
            Ok(None)
        }
        Err(_) => Err(MainError::NoMain(name.to_string())),
    }
}
