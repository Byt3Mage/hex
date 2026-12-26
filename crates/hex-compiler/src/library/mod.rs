//! The packages that come with the compiler, as their files in `library/`.

#[cfg(test)]
mod tests;

macro_rules! files {
    ($($path:literal),* $(,)?) => {
        &[$(($path, include_str!(concat!("../../library/", $path)))),*]
    };
}

pub const CORE: &[(&str, &str)] = files![
    "core.hxl",
    "core/alloc.hxl",
    "core/atomic.hxl",
    "core/c.hxl",
    "core/cell.hxl",
    "core/cmp.hxl",
    "core/fields.hxl",
    "core/float.hxl",
    "core/fmt.hxl",
    "core/hash.hxl",
    "core/iter.hxl",
    "core/marker.hxl",
    "core/mem.hxl",
    "core/num.hxl",
    "core/ops.hxl",
    "core/option.hxl",
    "core/ptr.hxl",
    "core/reflect.hxl",
    "core/slice.hxl",
    "core/target.hxl",
    "core/text.hxl",
    "core/trap.hxl",
];

pub const STD: &[(&str, &str)] = files!["std.hxl"];
