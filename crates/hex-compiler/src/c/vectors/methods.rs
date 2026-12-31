//! What vectors have of the methods of numbers, for each lane.
//!
//! Where an instruction does it and a compiler does not find that from plain operators, it is
//! asked for by the name that the compiler has for it. `OF_GCC(a, b)` is `a` for gcc and `b` for
//! clang.

use super::{
    Vector,
    lanes::{Kind, Lanes},
};
use crate::{
    c::{Failed, Writer, ops::Known},
    mir::instance::Intrinsic,
    target::{Arch, Features},
};

/// Which way a float goes to a whole number
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rounding {
    Floor,
    Ceil,
    Trunc,
    /// To the nearest, and from the middle away from 0
    Round,
}

impl Writer<'_> {
    /// `which` of the vectors `given`
    pub(in crate::c) fn each_lane(&mut self, which: Intrinsic, given: &[Known]) -> Result<String, Failed> {
        let (own, _) = self.vector(&given[0].info)?;
        let name = match which {
            Intrinsic::Abs => self.each(own, "abs", 1, |part, [x, ..]| {
                part.bitwise(x, "&", &part.ints().number(part.with(Kind::Signed).most()))
            })?,
            Intrinsic::CopySign => self.each(own, "copysign", 2, |part, [x, sign, _]| copysign(part, x, sign))?,
            Intrinsic::Sqrt => self.sqrt(own)?,
            Intrinsic::Floor => self.rounded(own, "floor", Rounding::Floor)?,
            Intrinsic::Ceil => self.rounded(own, "ceil", Rounding::Ceil)?,
            Intrinsic::Trunc => self.rounded(own, "trunc", Rounding::Trunc)?,
            Intrinsic::Round => self.rounded(own, "round", Rounding::Round)?,
            Intrinsic::MulAdd => self.mul_add(own)?,
            Intrinsic::CountOnes => self.each_of(own, "count_ones", 1, |this, part, [x, ..]| this.ones(part, x))?,
            Intrinsic::LeadingZeros => self.each_of(own, "leading_zeros", 1, |this, part, [x, ..]| {
                this.leading_zeros(part, x)
            })?,
            Intrinsic::TrailingZeros => self.each_of(own, "trailing_zeros", 1, |this, part, [x, ..]| {
                this.trailing_zeros(part, x)
            })?,
            Intrinsic::SwapBytes => {
                self.each_of(own, "swap_bytes", 1, |this, part, [x, ..]| this.swapped_bytes(part, x))?
            }
            Intrinsic::ReverseBits => self.each_of(own, "reverse_bits", 1, |this, part, [x, ..]| {
                this.reversed_bits(part, x)
            })?,
            Intrinsic::RotateLeft => self.each(own, "rotate_left", 2, |part, [x, n, _]| {
                turned(part, x, n, ["<<", ">>"])
            })?,
            Intrinsic::RotateRight => self.each(own, "rotate_right", 2, |part, [x, n, _]| {
                turned(part, x, n, [">>", "<<"])
            })?,
            _ => return Err(self.failed(format!("`{which:?}` of vectors"))),
        };
        let values: Vec<&str> = given.iter().map(|known| known.value.as_str()).collect();
        Ok(format!("{name}({})", values.join(", ")))
    }

    /// Whether this function may use what the feature `name` of processors is
    pub(super) fn has(&self, name: &str) -> bool {
        let known = self.db.target().features.and(self.context);
        Features::named(name).is_some_and(|needed| needed.without(known).is_empty())
    }

    fn is_for(&self, arch: Arch) -> bool {
        self.db.target().arch == arch
    }

    // ---------------------------------------------------------------------
    // Floats

    fn sqrt(&mut self, own: Vector) -> Result<String, Failed> {
        let part = own.part;
        let (is_x86, is_arm64) = (self.is_for(Arch::X86_64), self.is_for(Arch::Aarch64));
        let letter = if part.bits == 32 { "s" } else { "d" };
        let gcc = |x: &str| match part.bytes() {
            16 if is_x86 => Some(format!("__builtin_ia32_sqrtp{letter}({x})")),
            32 if is_x86 => Some(format!("__builtin_ia32_sqrtp{letter}256({x})")),
            64 if is_x86 => Some(format!("__builtin_ia32_sqrtp{letter}512_mask({x}, {x}, -1, 4)")),
            _ if is_arm64 => Some(format!("__builtin_aarch64_sqrt{}({x})", mode(part))),
            _ => None,
        };
        if (part.count == 0) || gcc("").is_none() {
            let small = if part.bits == 32 { "f" } else { "" };
            return self.by_lane(own, "sqrt", 1, |[x, ..]| format!("__builtin_sqrt{small}({x})"));
        }
        self.each(own, "sqrt", 1, |_, [x, ..]| {
            let gcc = gcc(x).unwrap_or_default();
            format!("OF_GCC({gcc}, __builtin_elementwise_sqrt({x}))")
        })
    }

    fn mul_add(&mut self, own: Vector) -> Result<String, Failed> {
        let part = own.part;
        let has_fma = self.has("fma");
        let builtin = match (self.db.target().arch, part.bits, part.count) {
            (Arch::X86_64, 32, 4) if has_fma => "__builtin_ia32_vfmaddps",
            (Arch::X86_64, 32, 8) if has_fma => "__builtin_ia32_vfmaddps256",
            (Arch::X86_64, 32, 16) if has_fma => "FMA_PS512",
            (Arch::X86_64, 64, 2) if has_fma => "__builtin_ia32_vfmaddpd",
            (Arch::X86_64, 64, 4) if has_fma => "__builtin_ia32_vfmaddpd256",
            (Arch::X86_64, 64, 8) if has_fma => "FMA_PD512",
            (Arch::Aarch64, 32, 2) => "__builtin_aarch64_fmav2sf",
            (Arch::Aarch64, 32, 4) => "__builtin_aarch64_fmav4sf",
            (Arch::Aarch64, 64, 2) => "__builtin_aarch64_fmav2df",
            _ => {
                let small = if part.bits == 32 { "f" } else { "" };
                return self.by_lane(own, "mul_add", 3, |[x, y, z]| {
                    format!("__builtin_fma{small}({x}, {y}, {z})")
                });
            }
        };
        self.each(own, "mul_add", 3, |_, [x, y, z]| {
            format!("FMA({builtin}, {x}, {y}, {z})")
        })
    }

    fn rounded(&mut self, own: Vector, name: &str, how: Rounding) -> Result<String, Failed> {
        let small = if own.part.bits == 32 { "f" } else { "" };
        let is_whole = self.is_for(Arch::Aarch64) || (own.part.bytes() >= 16);
        if (own.part.count == 0) || !is_whole {
            return self.by_lane(own, name, 1, |[x, ..]| format!("__builtin_{name}{small}({x})"));
        }
        self.each_of(own, name, 1, |this, part, [x, ..]| this.rounded_part(part, how, x))
    }

    fn rounded_part(&mut self, part: Lanes, how: Rounding, x: &str) -> String {
        let is_arm64 = self.is_for(Arch::Aarch64);
        let (name, way) = match how {
            Rounding::Floor => ("floor", 9),
            Rounding::Ceil => ("ceil", 10),
            Rounding::Trunc => ("trunc", 11),
            Rounding::Round => {
                // The number just below 0.5 takes all from the middle on to the next, and nothing
                // else.
                let half = if part.bits == 32 { "0x1.fffffep-2f" } else { "0x1.fffffffffffffp-2" };
                let more = copysign(part, &part.all(half), "from_");
                let moved = self.rounded_part(part, Rounding::Trunc, "moved_");
                let made = format!("({{ {0} from_ = {x}, moved_ = from_ + {more}; {moved}; }})", part.ty());
                return match is_arm64 {
                    true => format!("OF_GCC(__builtin_aarch64_round{}({x}), {made})", mode(part)),
                    false => made,
                };
            }
        };
        let of_clang = format!("__builtin_elementwise_{name}({x})");
        let letter = if part.bits == 32 { "s" } else { "d" };
        if is_arm64 {
            let name = if name == "trunc" { "btrunc" } else { name };
            return format!("OF_GCC(__builtin_aarch64_{name}{}({x}), {of_clang})", mode(part));
        }
        if self.has("sse4_1") {
            let of_gcc = match part.bytes() {
                16 => format!("__builtin_ia32_roundp{letter}({x}, {way})"),
                32 => format!("__builtin_ia32_roundp{letter}256({x}, {way})"),
                _ => format!("__builtin_ia32_rndscalep{letter}_mask({x}, {way}, {x}, -1, 4)"),
            };
            return format!("OF_GCC({of_gcc}, {of_clang})");
        }
        // From this number on a float has no bits after the point, so a sum with it loses them.
        // What the sum was rounded to is then made what was asked for.
        let whole = part.all(if part.bits == 32 { "0x1p23f" } else { "0x1p52" });
        let magnitude = part.bitwise("x_", "&", &part.ints().number(part.with(Kind::Signed).most()));
        let (one, zero) = (part.all("1"), part.all("0"));
        let less = |test: String| part.choose(&test, &one, &zero);
        let (ty, sign) = (part.ty(), copysign(part, "trunc_", "x_"));
        let down = less(part.test("near_", ">", "size_"));
        let trunc = part.choose(&part.test("size_", "<", &whole), &format!("(near_ - {down})"), "size_");
        let last = match how {
            Rounding::Floor => format!("signed_ - {}", less(part.test("signed_", ">", "x_"))),
            Rounding::Ceil => copysign(
                part,
                &format!("(signed_ + {})", less(part.test("signed_", "<", "x_"))),
                "x_",
            ),
            _ => "signed_".to_string(),
        };
        format!(
            "({{ {ty} x_ = {x}, size_ = {magnitude}, near_ = (size_ + {whole}) - {whole}; \
             {ty} trunc_ = {trunc}, signed_ = {sign}; {last}; }})"
        )
    }

    // ---------------------------------------------------------------------
    // The lesser and the greater

    /// `x` or `y`, whichever is first by `op`, one of `<` and `>` (spec 11.8.9, 11.8.15)
    pub(super) fn least(&self, part: Lanes, op: &str, x: &str, y: &str) -> String {
        let is_min = op == "<";
        let plain = part.choose(&part.test(y, op, x), y, x);
        if !part.is_float() {
            return match self.name_of_least(part, is_min) {
                Some((name, ty, more)) => {
                    let own = part.cast(&format!("{name}(({ty}){x}, ({ty}){y}{more})"));
                    format!("OF_GCC({own}, {plain})")
                }
                None => plain,
            };
        }
        let name = if is_min { "min" } else { "max" };
        if self.is_for(Arch::Aarch64) && (part.count > 0) {
            // Both do as the methods of numbers do.
            let of_gcc = format!("__builtin_aarch64_f{name}{}({x}, {y})", mode(part));
            return format!("OF_GCC({of_gcc}, __builtin_elementwise_{name}({x}, {y}))");
        }
        let letter = if part.bits == 32 { "s" } else { "d" };
        // This is `x` when either is a NaN, and when they are equal.
        let first = match part.bytes() {
            16 if self.is_for(Arch::X86_64) => {
                format!("OF_GCC(__builtin_ia32_{name}p{letter}({y}, {x}), {plain})")
            }
            32 if self.is_for(Arch::X86_64) => {
                format!("OF_GCC(__builtin_ia32_{name}p{letter}256({y}, {x}), {plain})")
            }
            64 if self.is_for(Arch::X86_64) => {
                format!("OF_GCC(__builtin_ia32_{name}p{letter}512_mask({y}, {x}, {x}, -1, 4), {plain})")
            }
            _ => plain,
        };
        let ints = part.ints();
        // Two that are equal have the same bits, but for the sign of a zero.
        let same = part.test(x, "==", y);
        let signed = match is_min {
            true => part.bitwise(&first, "|", &ints.bitwise(&same, "&", &ints.cast(y))),
            false => part.bitwise(&first, "&", &format!("(~{same} | {})", ints.cast(y))),
        };
        part.choose(&part.test(x, "!=", x), y, &signed)
    }

    /// What gcc calls the instruction for it, the type that it takes, and what else it takes
    fn name_of_least(&self, part: Lanes, is_min: bool) -> Option<(String, String, String)> {
        if !self.is_for(Arch::X86_64) || (part.count == 0) {
            return None;
        }
        let is_signed = part.is_signed();
        let (letter, ty) = match part.bits {
            8 => ("b", format!("C{}", part.bytes())),
            16 => ("w", part.with(Kind::Signed).ty()),
            32 => ("d", part.with(Kind::Signed).ty()),
            _ => ("q", part.with(Kind::Signed).ty()),
        };
        let (size, more) = match (part.bytes(), part.bits) {
            (16, 64) if self.has("avx512vl") => ("128_mask", true),
            (32, 64) if self.has("avx512vl") => ("256_mask", true),
            (64, _) => ("512_mask", true),
            (_, 64) => return None,
            (32, _) => ("256", false),
            (16, 8) if !is_signed || self.has("sse4_1") => ("128", false),
            (16, 16) if is_signed || self.has("sse4_1") => ("128", false),
            (16, 32) if self.has("sse4_1") => ("128", false),
            _ => return None,
        };
        let name = format!(
            "__builtin_ia32_p{}{}{letter}{size}",
            if is_min { "min" } else { "max" },
            if is_signed { "s" } else { "u" }
        );
        let more = if more { format!(", ({ty}){{}}, -1") } else { String::new() };
        Some((name, ty, more))
    }

    // ---------------------------------------------------------------------
    // Bits

    /// The type of the same bits as bytes
    fn bytes_of(&mut self, part: Lanes) -> Lanes {
        let bytes = Lanes { kind: Kind::Unsigned, bits: 8, count: part.bytes() };
        self.part_ty(bytes);
        bytes
    }

    fn ones(&mut self, part: Lanes, x: &str) -> String {
        let ints = part.ints();
        let ty = ints.ty();
        if part.count == 0 {
            return format!("(({})__builtin_popcountll((u64)({ty}){x}))", part.ty());
        }
        let bytes = self.bytes_of(part);
        let in_bytes = match part.bytes() {
            16 | 32 | 64 if self.has_table() => {
                // The count of each half of a byte is in a table.
                let ones: Vec<String> = (0..part.bytes())
                    .map(|byte| (byte % 16).count_ones().to_string())
                    .collect();
                let table = format!("(({}){{{}}})", bytes.ty(), ones.join(", "));
                let low = self.by_table(bytes, &table, "(n_ & 15)");
                let high = self.by_table(bytes, &table, "((n_ >> 4) & 15)");
                format!("({{ {0} n_ = ({0}){x}; {low} + {high}; }})", bytes.ty())
            }
            _ => {
                let [m1, m2, m4] = [0x55, 0x33, 0x0f].map(|mask: u64| ints.number(spread(mask, part.bits)));
                format!(
                    "({{ {ty} n_ = ({ty}){x}; n_ = n_ - ((n_ >> 1) & {m1}); \
                     n_ = (n_ & {m2}) + ((n_ >> 2) & {m2}); (n_ + (n_ >> 4)) & {m4}; }})"
                )
            }
        };
        if (part.bits == 64) && self.is_for(Arch::X86_64) {
            // One instruction sums each eight bytes.
            let (size, char) = (part.bytes(), format!("C{}", part.bytes()));
            let name = format!("__builtin_ia32_psadbw{}", size * 8);
            return part.cast(&format!("{name}(({char}){in_bytes}, ({char}){{}})"));
        }
        let mut sums = String::new();
        let mut by = part.bits / 2;
        while by >= 8 {
            sums.push_str(&format!("s_ = s_ + (s_ >> {by}); "));
            by /= 2;
        }
        let most = ints.number(i128::from((part.bits * 2) - 1));
        part.cast(&format!("({{ {ty} s_ = ({ty}){in_bytes}; {sums}s_ & {most}; }})"))
    }

    fn leading_zeros(&mut self, part: Lanes, x: &str) -> String {
        let ty = part.ints().ty();
        if part.count == 0 {
            let bits = part.bits;
            return format!(
                "({{ u64 n_ = ({ty}){x}; ({})(n_ ? (__builtin_clzll(n_) - {}) : {bits}); }})",
                part.ty(),
                64 - bits
            );
        }
        // Every bit below the highest is set, and then the others are counted.
        let mut fill = String::new();
        let mut by = 1;
        while by < part.bits {
            fill.push_str(&format!("z_ = z_ | (z_ >> {by}); "));
            by *= 2;
        }
        let ones = self.ones(part, "(~z_)");
        format!("({{ {ty} z_ = ({ty}){x}; {fill}{ones}; }})")
    }

    fn trailing_zeros(&mut self, part: Lanes, x: &str) -> String {
        let ints = part.ints();
        let ty = ints.ty();
        if part.count == 0 {
            return format!(
                "({{ u64 n_ = ({ty}){x}; ({})(n_ ? __builtin_ctzll(n_) : {}); }})",
                part.ty(),
                part.bits
            );
        }
        let ones = self.ones(part, "z_");
        format!(
            "({{ {ty} z_ = ({ty}){x}; z_ = ~z_ & (z_ - {}); {ones}; }})",
            ints.number(1)
        )
    }

    fn swapped_bytes(&mut self, part: Lanes, x: &str) -> String {
        let ints = part.ints();
        let ty = ints.ty();
        let size = part.bits / 8;
        if size == 1 {
            return x.to_string();
        }
        if part.count == 0 {
            return format!("(({})__builtin_bswap{}(({ty}){x}))", part.ty(), part.bits);
        }
        let bytes = self.bytes_of(part);
        let from: Vec<String> = (0..part.bytes())
            .map(|byte| (((byte / size) * size) + (size - 1 - (byte % size))).to_string())
            .collect();
        let shuffled = format!(
            "({{ {0} b_ = ({0}){x}; __builtin_shufflevector(b_, b_, {1}); }})",
            bytes.ty(),
            from.join(", ")
        );
        if self.has_table() {
            return part.cast(&shuffled);
        }
        // gcc would take each byte by itself. Halves of a lane change places, then those of each.
        let mut steps = String::new();
        let mut by = part.bits / 2;
        while by >= 8 {
            let mask = ints.number(spread_to((1 << by) - 1, by * 2, part.bits));
            steps.push_str(&format!("w_ = ((w_ >> {by}) & {mask}) | ((w_ & {mask}) << {by}); "));
            by /= 2;
        }
        let steps = part.cast(&format!("({{ {ty} w_ = ({ty}){x}; {steps}w_; }})"));
        format!("OF_GCC({steps}, {})", part.cast(&shuffled))
    }

    fn reversed_bits(&mut self, part: Lanes, x: &str) -> String {
        let ints = part.ints();
        let ty = ints.ty();
        if part.count == 0 {
            return format!("(({})(reverse_bits(({ty}){x}) >> {}))", part.ty(), 64 - part.bits);
        }
        let swapped = self.swapped_bytes(part, x);
        let steps: String = [(4, 0x0f), (2, 0x33), (1, 0x55)]
            .map(|(by, mask)| {
                let mask = ints.number(spread(mask, part.bits));
                format!("r_ = ((r_ >> {by}) & {mask}) | ((r_ & {mask}) << {by}); ")
            })
            .concat();
        part.cast(&format!("({{ {ty} r_ = ({ty}){swapped}; {steps}r_; }})"))
    }

    // ---------------------------------------------------------------------
    // Tables of 16 bytes

    /// Whether an instruction looks up bytes in a table
    pub(super) fn has_table(&self) -> bool {
        self.is_for(Arch::Aarch64) || (self.is_for(Arch::X86_64) && self.has("ssse3"))
    }

    /// Each byte of `table` that a byte of `from`, less than 16, says. `bytes` is the type of
    /// both. Of more than 16 bytes, each 16 have a table of their own.
    pub(super) fn by_table(&self, bytes: Lanes, table: &str, from: &str) -> String {
        match (self.db.target().arch, bytes.count) {
            (Arch::Aarch64, _) => format!("TABLE_16({table}, {from})"),
            (_, 16) => bytes.cast(&format!("__builtin_ia32_pshufb128((C16){table}, (C16){from})")),
            (_, 32) => bytes.cast(&format!("__builtin_ia32_pshufb256((C32){table}, (C32){from})")),
            _ => bytes.cast(&format!("TABLE_64((C64){table}, (C64){from})")),
        }
    }

    /// The same for any bytes in `from`, with 0 for those that are not less than 16
    pub(super) fn by_whole_table(&self, bytes: Lanes, table: &str, from: &str) -> String {
        if self.db.target().arch == Arch::Aarch64 {
            // The instruction gives 0 there.
            return self.by_table(bytes, table, from);
        }
        // This one does so where the highest bit is set, and otherwise reads the lowest four. The
        // sum is as large as a byte can be where it is larger.
        let far = format!("ADD_{}({from}, {})", bytes.count, bytes.number(0x70));
        self.by_table(bytes, table, &far)
    }
}

/// The magnitude of `x` with the sign of `sign`
fn copysign(part: Lanes, x: &str, sign: &str) -> String {
    let ints = part.ints();
    let [size, highest] = [part.with(Kind::Signed).most(), 1 << (part.bits - 1)].map(|mask| ints.number(mask));
    let (size, highest) = (part.bitwise(x, "&", &size), part.bitwise(sign, "&", &highest));
    part.bitwise(&size, "|", &highest)
}

/// `x` turned by `n` in the direction of the first sign of C
fn turned(part: Lanes, x: &str, n: &str, [to, back]: [&str; 2]) -> String {
    let ints = part.ints();
    let most = ints.number(i128::from(part.bits - 1));
    let own = ints.bitwise(n, "&", &most);
    let rest = ints.bitwise(&ints.wrapped(&ints.number(0), "-", &ints.cast(n)), "&", &most);
    let x = ints.cast(x);
    part.bitwise(&ints.wrapped(&x, to, &own), "|", &ints.wrapped(&x, back, &rest))
}

/// What gcc for arm64 calls a register of floats
fn mode(part: Lanes) -> String {
    format!("v{}{}", part.count, if part.bits == 32 { "sf" } else { "df" })
}

/// `mask`, of 8 bits, in each byte of a number of `bits` bits
fn spread(mask: u64, bits: u32) -> i128 {
    spread_to(mask, 8, bits)
}

/// `mask`, of `width` bits, as often as a number of `bits` bits has room for it
fn spread_to(mask: u64, width: u32, bits: u32) -> i128 {
    let all = (0..(bits / width)).fold(0_u64, |all, index| all | (mask << (index * width)));
    all.into()
}
