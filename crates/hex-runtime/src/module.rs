//! The module `runtime`: the runtime's functions as a hex-vm module, which
//! compiled modules import and link against. It exports the collector's
//! natives (allocation and the write barriers), `gc_collect`, the
//! `GC_COLLECT` syscall that `Runtime`'s host answers, `write`, the `WRITE`
//! syscall that sends bytes to the runtime's output, and `float_text`, the
//! native that writes a float as text.
//!
//! Each export carries the signature tag of its word counts (`word_tag`),
//! the tag compilers import the runtime's functions with.

use hex_vm::{Export, FnType, Function, HandlerSpan, RawModule};

use crate::{
    gc::{gc_alloc, gc_alloc_array, gc_barrier, gc_barrier_range},
    syscode,
    text::float_text,
    word_tag,
};

/// The module's name, which importers name.
pub const NAME: &str = "runtime";

/// A function the module exports, with its word counts.
const fn function(ty: FnType, narg: u8, nret: u8) -> Function {
    Function {
        ty,
        narg,
        nret,
        nreg: if narg > nret { narg } else { nret },
        handlers: HandlerSpan { start: 0, end: 0 },
    }
}

#[rustfmt::skip]
const FUNCTIONS: [Function; 7] = [
    function(FnType::Native { ptr: gc_alloc },          2, 1),
    function(FnType::Native { ptr: gc_alloc_array },    2, 1),
    function(FnType::Native { ptr: gc_barrier },        1, 0),
    function(FnType::Native { ptr: gc_barrier_range },  2, 0),
    function(FnType::Host { syscode: syscode::GC_COLLECT }, 0, 0),
    function(FnType::Host { syscode: syscode::WRITE },  2, 0),
    function(FnType::Native { ptr: float_text },        5, 1),
];

#[rustfmt::skip]
const EXPORTS: [Export<'static>; 7] = [
    Export { name: "gc_alloc",         func: 0, sig: word_tag(2, 1) },
    Export { name: "gc_alloc_array",   func: 1, sig: word_tag(2, 1) },
    Export { name: "gc_barrier",       func: 2, sig: word_tag(1, 0) },
    Export { name: "gc_barrier_range", func: 3, sig: word_tag(2, 0) },
    Export { name: "gc_collect",       func: 4, sig: word_tag(0, 0) },
    Export { name: "write",            func: 5, sig: word_tag(2, 0) },
    Export { name: "float_text",       func: 6, sig: word_tag(5, 1) },
];

/// The module, to verify and link with the modules that import it.
pub fn raw() -> RawModule<'static> {
    RawModule {
        name: NAME,
        instructions: &[],
        functions: &FUNCTIONS,
        handlers: &[],
        imports: &[],
        exports: &EXPORTS,
        data: &[],
        relocations: &[],
    }
}
