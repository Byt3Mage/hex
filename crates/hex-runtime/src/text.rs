//! Text the runtime produces for compiled programs: a float as text, which
//! `Format` in `core` uses for `f32` and `f64`. Converting a float to its
//! shortest exact decimal form is a large, subtle algorithm, so the runtime
//! uses Rust's, and the compiler's compile-time interpreter calls the same
//! function, so both ways of running a program print alike.
//!
//! The text is Rust's: `Display` for plain floats (`1`, `1.5`, `-0`, `inf`,
//! `NaN`), `{:.p}` with a precision, and `LowerExp` for the exponent form
//! (`1.5e3`).

use std::fmt::Write;

use hex_vm::{Ctx, Flow, Trap, word};

/// Flag bits of `float_text`'s second argument.
pub mod flags {
    /// The bits are an `f32`'s, in the low 32 bits.
    pub const SINGLE: u64 = 1;
    /// The exponent form, as `{:e}`.
    pub const EXPONENT: u64 = 2;
}

/// The text of a float, given its bits and `flags`, with `precision`
/// digits after the point when it is not negative. Writes as much of it as
/// fits into `out` and gives its whole length in bytes, so a caller whose
/// buffer was too small can try again with a larger one.
pub fn float(bits: u64, flag_bits: u64, precision: i64, out: &mut [u8]) -> usize {
    let mut text = String::new();
    let exponent = (flag_bits & flags::EXPONENT) != 0;
    // An `f32` keeps its own shortest form; widening it first would show
    // digits it never had.
    if (flag_bits & flags::SINGLE) != 0 {
        write_float(&mut text, f32::from_bits(bits as u32), exponent, precision);
    } else {
        write_float(&mut text, f64::from_bits(bits), exponent, precision);
    }
    let fits = text.len().min(out.len());
    out[..fits].copy_from_slice(&text.as_bytes()[..fits]);
    text.len()
}

/// Writes `value` in the form the arguments of `float` choose.
fn write_float<F: std::fmt::Display + std::fmt::LowerExp>(text: &mut String, value: F, exponent: bool, precision: i64) {
    // Writing to a `String` cannot fail.
    let _ = match (exponent, usize::try_from(precision).ok()) {
        (false, None) => write!(text, "{value}"),
        (false, Some(digits)) => write!(text, "{value:.digits$}"),
        (true, None) => write!(text, "{value:e}"),
        (true, Some(digits)) => write!(text, "{value:.digits$e}"),
    };
}

/// `float_text(bits, flags, precision, ptr, len) -> len`: `float` as a
/// native, writing into the `len` bytes of VM memory at `ptr`.
pub fn float_text(ctx: Ctx) -> Flow {
    let base = ctx.arg_base();
    let &[bits, flag_bits, precision, ptr, len] = ctx.args() else {
        return Flow::Trap(Trap::Unreachable);
    };
    let Ctx { regs, mem, .. } = ctx;
    let Some(out) = range(ptr, len).and_then(|range| mem.get_mut(range)) else {
        return Flow::Trap(Trap::MemoryOOB);
    };
    let needed = float(bits, flag_bits, precision as i64, out);
    // The result goes back in the first register of the call's window.
    regs[base] = needed as word;
    Flow::Continue
}

/// The byte range `len` bytes from `ptr` covers, if it is representable.
pub fn range(ptr: word, len: word) -> Option<std::ops::Range<usize>> {
    let start = usize::try_from(ptr).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    Some(start..end)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The whole text of a float, with a buffer large enough for it.
    fn text(bits: u64, flag_bits: u64, precision: i64) -> String {
        let mut out = [0u8; 64];
        let len = float(bits, flag_bits, precision, &mut out);
        String::from_utf8(out[..len].to_vec()).expect("float text is ASCII")
    }

    #[test]
    fn floats_as_text() {
        assert_eq!(text(1.5f64.to_bits(), 0, -1), "1.5");
        assert_eq!(text(0.1f32.to_bits() as u64, flags::SINGLE, -1), "0.1");
        assert_eq!(text(2.0f64.to_bits(), 0, 3), "2.000");
        assert_eq!(text(1234.5f64.to_bits(), flags::EXPONENT, -1), "1.2345e3");
        assert_eq!(text(f64::NAN.to_bits(), 0, -1), "NaN");
    }

    /// Too small a buffer gets what fits, and the whole length.
    #[test]
    fn a_short_buffer_gets_the_length() {
        let mut out = [0u8; 2];
        assert_eq!(float(123.25f64.to_bits(), 0, -1, &mut out), 6);
        assert_eq!(&out, b"12");
    }
}
