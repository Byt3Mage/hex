//! `core`, the one package that is a part of the compiler, as its files in `library/`.
//! The other libraries are packages like any other, in the folder `library` of the
//! repository.

#[cfg(test)]
pub(crate) mod tests;

macro_rules! files {
    ($($path:literal),* $(,)?) => {
        &[$(($path, include_str!(concat!("../../library/", $path)))),*]
    };
}

pub const CORE: &[(&str, &str)] = files![
    "core.hxl",
    "core/allocator.hxl",
    "core/atomic.hxl",
    "core/c.hxl",
    "core/cell.hxl",
    "core/cmp.hxl",
    "core/cpu.hxl",
    "core/derives.hxl",
    "core/float.hxl",
    "core/format.hxl",
    "core/hasher.hxl",
    "core/iter.hxl",
    "core/macros.hxl",
    "core/marker.hxl",
    "core/mem.hxl",
    "core/num.hxl",
    "core/ops.hxl",
    "core/option.hxl",
    "core/parse.hxl",
    "core/ptr.hxl",
    "core/reflect.hxl",
    "core/routines.hxl",
    "core/slice.hxl",
    "core/spirv.hxl",
    "core/target.hxl",
    "core/text.hxl",
    "core/trap.hxl",
    "core/utf8.hxl",
    "core/vector.hxl",
];
