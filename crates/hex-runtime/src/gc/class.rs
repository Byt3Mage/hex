//! Size classes and the layout of small-object pages.
//!
//! A small page is `PAGE_SIZE` bytes, aligned to `PAGE_SIZE`, and holds the slots of one
//! size class:
//!
//! ```text
//! [header: 16 bytes][marks: u8 * cap][pad][shapes: u16 * cap][pad][slots: size * cap]
//! ```
//!
//! Marks and shape ids sit beside the slots instead of in object headers. Objects carry no
//! per-object overhead, and sweeping a page reads only its mark bytes.

pub const PAGE_SIZE: usize = 16 * 1024;
pub const PAGE_HEADER: usize = 16;
pub const NUM_CLASSES: usize = 56;

/// Largest object served from small pages. Larger objects get a span of whole pages.
pub const MAX_SMALL: usize = 4096;

#[derive(Clone, Copy)]
pub struct Class {
    pub size: usize,
    pub cap: usize,
    pub shapes_off: usize,
    pub data_off: usize,
    /// `ceil(2^32 / size)`. `(offset * recip) >> 32 == offset / size` for every offset inside
    /// a page: with `e = recip * size - 2^32 < size`, the error term is
    /// `offset * e / 2^32 < 2^14 * 2^12 / 2^32 < 1 / size`, which can never carry into the
    /// quotient.
    pub recip: u64,
}

pub static CLASSES: [Class; NUM_CLASSES] = classes();

/// Size class of every small size, indexed by `size.div_ceil(8)`.
static CLASS_OF: [u8; (MAX_SMALL / 8) + 1] = class_table();

/// Size class for an object of `size` bytes, where `size <= MAX_SMALL`.
#[inline(always)]
pub fn class_of(size: usize) -> usize {
    CLASS_OF[size.div_ceil(8)] as usize
}

/// Sizes step by 8 up to 128. Above that, each doubling range is split into 8 classes,
/// which keeps the space lost to rounding under 12.5%.
const fn classes() -> [Class; NUM_CLASSES] {
    let mut out = [Class {
        size: 0,
        cap: 0,
        shapes_off: 0,
        data_off: 0,
        recip: 0,
    }; NUM_CLASSES];
    let mut size = 0;
    let mut step = 8;
    let mut i = 0;
    while i < NUM_CLASSES {
        size += step;
        out[i] = layout(size);
        if (size >= 128) && size.is_power_of_two() {
            step *= 2;
        }
        i += 1;
    }
    out
}

/// The largest slot count whose marks, shapes and slots all fit in one page.
const fn layout(size: usize) -> Class {
    let mut cap = (PAGE_SIZE - PAGE_HEADER) / (size + 3);
    loop {
        let shapes_off = (PAGE_HEADER + cap).next_multiple_of(2);
        let data_off = (shapes_off + (2 * cap)).next_multiple_of(8);
        if (data_off + (cap * size)) <= PAGE_SIZE {
            let recip = (1u64 << 32).div_ceil(size as u64);
            return Class { size, cap, shapes_off, data_off, recip };
        }
        cap -= 1;
    }
}

const fn class_table() -> [u8; (MAX_SMALL / 8) + 1] {
    let sizes = classes();
    let mut table = [0u8; (MAX_SMALL / 8) + 1];
    let mut k = 0;
    let mut class = 0;
    while k < table.len() {
        while sizes[class].size < (k * 8) {
            class += 1;
        }
        table[k] = class as u8;
        k += 1;
    }
    table
}
