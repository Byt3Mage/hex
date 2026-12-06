//! The runtime's functions a module imports, from the module `runtime`
//! that `hex-runtime` provides. Each is imported with the signature tag of
//! its word counts (`hex_runtime::tags::word_tag`), which the runtime's
//! exports carry too.
//!
//! # How to add a row
//!
//! Export the function from `hex-runtime`'s `runtime` module first, then
//! add a variant to `RuntimeFn` and a row with its export name and word
//! counts. The test checks every row against the runtime's exports.

/// The module the runtime's functions are imported from.
pub const RUNTIME_MODULE: &str = hex_runtime::module::NAME;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeFn {
    /// `gc_alloc(size, shape) -> ptr`, null when the heap is full.
    Alloc,
    /// `gc_alloc_array(shape, count) -> ptr`, null when the heap is full.
    AllocArray,
    /// `gc_barrier_range(start, len)`.
    BarrierRange,
    /// `gc_collect()`: a full collection.
    Collect,
    /// `write(ptr, len)`: the bytes, to the runtime's output.
    Write,
    /// `float_text(bits, flags, precision, ptr, len) -> len`: a float as text.
    FloatText,
}

#[rustfmt::skip]
const ROWS: &[(RuntimeFn, &str, u32, u32)] = &[
    // function               export name          narg  nret
    (RuntimeFn::Alloc,        "gc_alloc",          2,    1),
    (RuntimeFn::AllocArray,   "gc_alloc_array",    2,    1),
    (RuntimeFn::BarrierRange, "gc_barrier_range",  2,    0),
    (RuntimeFn::Collect,      "gc_collect",        0,    0),
    (RuntimeFn::Write,        "write",             2,    0),
    (RuntimeFn::FloatText,    "float_text",        5,    1),
];

/// The export name and word counts of `which`.
pub fn row(which: RuntimeFn) -> (&'static str, u32, u32) {
    let &(_, name, narg, nret) = ROWS
        .iter()
        .find(|row| row.0 == which)
        .expect("every runtime function has a row");
    (name, narg, nret)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hex_runtime::word_tag;

    /// Every row names an export of the runtime's module with the same
    /// word counts and signature tag.
    #[test]
    fn rows_match_the_runtime_module() {
        let module = hex_runtime::module::raw();
        assert_eq!(module.name, RUNTIME_MODULE);
        for &(_, name, narg, nret) in ROWS {
            let export = module
                .exports
                .iter()
                .find(|export| export.name == name)
                .unwrap_or_else(|| panic!("the runtime exports no `{name}`"));
            let function = &module.functions[usize::from(export.func)];
            assert_eq!(
                (u32::from(function.narg), u32::from(function.nret)),
                (narg, nret),
                "`{name}`"
            );
            assert_eq!(export.sig, word_tag(narg, nret), "`{name}`");
        }
    }
}
