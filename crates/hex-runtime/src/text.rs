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
    let digits = usize::try_from(precision).ok();
    // Digits past `EXACT_DIGITS` are zeros, written below without being
    // formatted: formatting takes at most `u16::MAX` digits.
    let shown = digits.map(|digits| digits.min(EXACT_DIGITS));
    // An `f32` keeps its own shortest form; widening it first would show
    // digits it never had.
    let finite = if (flag_bits & flags::SINGLE) != 0 {
        let value = f32::from_bits(bits as u32);
        write_float(&mut text, value, exponent, shown);
        value.is_finite()
    } else {
        let value = f64::from_bits(bits);
        write_float(&mut text, value, exponent, shown);
        value.is_finite()
    };
    // `NaN` and the infinities have no digits to pad.
    let zeros = match (finite, digits, shown) {
        (true, Some(digits), Some(shown)) => digits - shown,
        _ => 0,
    };
    // The zeros follow the last digit: before an exponent's `e`, or at the
    // end.
    let at = match exponent {
        true => text.find('e').unwrap_or(text.len()),
        false => text.len(),
    };
    let (head, tail) = text.as_bytes().split_at(at);
    let mut writer = Writer { out, at: 0 };
    writer.put(head);
    writer.zeros(zeros);
    writer.put(tail);
    head.len().saturating_add(zeros).saturating_add(tail.len())
}

/// The digits after the point, or after the first in an exponent's form,
/// past which every float's are zeros: an `f64`'s exact decimal value ends
/// within 1,074 digits after the point, the most an `f32`'s or an
/// `f64`'s takes, and has fewer significant digits than that.
const EXACT_DIGITS: usize = 1100;

/// Bytes written to the front of `out`, as many as fit.
struct Writer<'o> {
    out: &'o mut [u8],
    at: usize,
}

impl Writer<'_> {
    fn put(&mut self, bytes: &[u8]) {
        let room = self.out.get_mut(self.at..).unwrap_or_default();
        let fits = bytes.len().min(room.len());
        room[..fits].copy_from_slice(&bytes[..fits]);
        self.at += fits;
    }

    fn zeros(&mut self, count: usize) {
        let room = self.out.get_mut(self.at..).unwrap_or_default();
        let fits = count.min(room.len());
        room[..fits].fill(b'0');
        self.at += fits;
    }
}

/// Writes `value` in the form the arguments of `float` choose, with
/// `digits` digits after the point when given, at most `EXACT_DIGITS`.
fn write_float<F: std::fmt::Display + std::fmt::LowerExp>(
    text: &mut String,
    value: F,
    exponent: bool,
    digits: Option<usize>,
) {
    // Writing to a `String` cannot fail.
    let _ = match (exponent, digits) {
        (false, None) => write!(text, "{value}"),
        (false, Some(digits)) => write!(text, "{value:.digits$}"),
        (true, None) => write!(text, "{value:e}"),
        (true, Some(digits)) => write!(text, "{value:.digits$e}"),
    };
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

    /// The whole text of a float, however long.
    fn long_text(bits: u64, flag_bits: u64, precision: i64) -> String {
        let len = float(bits, flag_bits, precision, &mut []);
        let mut out = vec![0u8; len];
        assert_eq!(float(bits, flag_bits, precision, &mut out), len);
        String::from_utf8(out).expect("float text is ASCII")
    }

    /// Past the digits a float has, the zeros added are the ones Rust's
    /// own formatting gives, which takes at most `u16::MAX` digits.
    #[test]
    fn many_digits_are_exact_then_zeros() {
        let tiny = f64::from_bits(1);
        assert_eq!(long_text(tiny.to_bits(), 0, 5000), format!("{tiny:.5000}"));
        let third = 1.0f64 / 3.0;
        assert_eq!(long_text(third.to_bits(), 0, 3000), format!("{third:.3000}"));
        assert_eq!(
            long_text(third.to_bits(), flags::EXPONENT, 3000),
            format!("{third:.3000e}")
        );
        let small = 0.1f32;
        assert_eq!(
            long_text(u64::from(small.to_bits()), flags::SINGLE, 2000),
            format!("{small:.2000}")
        );
        assert_eq!(long_text(f64::INFINITY.to_bits(), 0, 70_000), "inf");
    }

    /// A precision past what any text could hold gives its length, and as
    /// much text as fits, never a panic.
    #[test]
    fn a_vast_precision_gives_its_length() {
        let mut out = [0u8; 8];
        // `1.`, then every digit asked for.
        assert_eq!(float(1.5f64.to_bits(), 0, i64::MAX, &mut out), (i64::MAX as usize) + 2);
        assert_eq!(&out, b"1.500000");
        assert_eq!(float(f64::NAN.to_bits(), 0, i64::MAX, &mut out), 3);
    }

    /// Too small a buffer gets what fits, and the whole length.
    #[test]
    fn a_short_buffer_gets_the_length() {
        let mut out = [0u8; 2];
        assert_eq!(float(123.25f64.to_bits(), 0, -1, &mut out), 6);
        assert_eq!(&out, b"12");
    }
}
