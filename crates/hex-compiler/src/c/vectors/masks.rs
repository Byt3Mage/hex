//! What is asked of masks, and masks made of bits.

use super::{
    Vector,
    lanes::{Kind, Lanes, cut},
};
use crate::{
    c::{Failed, Writer, types::int},
    target::Arch,
};
impl Writer<'_> {
    /// A function that takes two vectors like `own`, and tells whether `f` gives a flag for any
    /// lane.
    pub(super) fn any_test(
        &mut self,
        own: Vector,
        name: &str,
        f: impl Fn(Lanes, [&str; 3]) -> String,
    ) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        self.helper(own, name, ("u8", &format!("{ty} a, {ty} b")), |this, code| {
            let flags = own.part.ints();
            code.line(&format!("{} found = {};", flags.ty(), flags.number(0)));
            for index in 0..own.parts {
                let [a, b] = ["a", "b"].map(|name| format!("{name}.p[{index}]"));
                code.line(&format!("found |= {};", f(own.part, [&a, &b, ""])));
            }
            code.line(&format!("return {};", this.any_of(flags, "found")));
            Ok(())
        })
    }

    /// Whether any lane of `flags`, which has all bits or none in each, is set
    pub(super) fn any_of(&self, part: Lanes, flags: &str) -> String {
        let is_x86 = self.db.target().arch == Arch::X86_64;
        match (part.count, part.bytes()) {
            (0, _) => format!("({flags} != 0)"),
            (_, bytes @ (1 | 2 | 4 | 8)) => format!("(BITS({}, {flags}) != 0)", int(false, bytes.into())),
            (_, 16) if is_x86 => format!("(__builtin_ia32_pmovmskb128((C16){flags}) != 0)"),
            (_, 32) if is_x86 => format!("(__builtin_ia32_pmovmskb256((C32){flags}) != 0)"),
            (_, 16) => format!("ANY_16({flags})"),
            (count, _) => {
                let half = count / 2;
                let folded = format!("({} | {})", cut(flags, 0, half), cut(flags, half, half));
                self.any_of(part.of(half), &folded)
            }
        }
    }

    /// Whether any lane of a mask is set, or all are
    pub(super) fn any_lane(&mut self, own: Vector, is_all: bool) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        let (name, not) = if is_all { ("all", "~") } else { ("any", "") };
        self.helper(own, name, ("u8", &format!("{ty} a")), |this, code| {
            let flags = own.part.ints();
            let all: Vec<String> = (0..own.parts)
                .map(|index| format!("{not}{}", flags.cast(&format!("a.p[{index}]"))))
                .collect();
            code.line(&format!("{} found = {};", flags.ty(), all.join(" | ")));
            let any = this.any_of(flags, "found");
            code.line(&format!("return {any}{};", if is_all { " ^ 1" } else { "" }));
            Ok(())
        })
    }

    pub(super) fn bits_of_mask(&mut self, own: Vector) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        self.helper(own, "to_bits", ("u64", &format!("{ty} a")), |this, code| {
            let flags = own.part.ints();
            code.line("u64 bits = 0;");
            for index in 0..own.parts {
                code.line(&format!(
                    "{{ {} own = {};",
                    flags.ty(),
                    flags.cast(&format!("a.p[{index}]"))
                ));
                let found = this.bits_of_part(flags, "own");
                code.line(&format!("  bits |= {found} << {}; }}", index * flags.len()));
            }
            code.line("return bits;");
            Ok(())
        })
    }

    /// A bit for each lane of `flags`, as a `u64`
    fn bits_of_part(&mut self, part: Lanes, flags: &str) -> String {
        let is_x86 = self.db.target().arch == Arch::X86_64;
        match (part.count, part.bytes(), part.bits) {
            (0, ..) => format!("(u64)({flags} & 1)"),
            (count, 64, _) => {
                let half = part.of(count / 2);
                let [low, high] = [0, count / 2].map(|first| cut(flags, first, count / 2));
                format!(
                    "({} | ({} << {}))",
                    self.bits_of_part(half, &low),
                    self.bits_of_part(half, &high),
                    count / 2
                )
            }
            (_, 32, 32) if is_x86 => format!("(u64)(u32)__builtin_ia32_movmskps256((F32){flags})"),
            (_, 32, 64) if is_x86 => format!("(u64)(u32)__builtin_ia32_movmskpd256((D32){flags})"),
            (_, 32, 8) if is_x86 => format!("(u64)(u32)__builtin_ia32_pmovmskb256((C32){flags})"),
            (_, 32, _) if is_x86 => {
                let [low, high] = [0, 8].map(|first| cut(flags, first, 8));
                format!(
                    "(u64)(u32)__builtin_ia32_pmovmskb128((C16)__builtin_ia32_packsswb128((H16){low}, (H16){high}))"
                )
            }
            (_, 16, 32) if is_x86 => format!("(u64)(u32)__builtin_ia32_movmskps((F16){flags})"),
            (_, 16, 64) if is_x86 => format!("(u64)(u32)__builtin_ia32_movmskpd((D16){flags})"),
            (_, 16, 8) if is_x86 => format!("(u64)(u32)__builtin_ia32_pmovmskb128((C16){flags})"),
            _ => {
                // Each lane as a byte, eight to a word, whose bits a product moves together.
                let bytes = Lanes { kind: Kind::Unsigned, bits: 8, count: part.count };
                self.part_ty(bytes);
                let own = match part.bits {
                    8 => flags.to_string(),
                    _ => format!("__builtin_convertvector({flags}, {})", bytes.ty()),
                };
                match part.count {
                    count @ (2 | 4 | 8) => format!("BITS_OF_8((u64)BITS({}, {own}))", int(false, count.into())),
                    _ => format!("({{ Q16 all = (Q16){own}; BITS_OF_8(all[0]) | (BITS_OF_8(all[1]) << 8); }})"),
                }
            }
        }
    }

    pub(super) fn mask_of_bits(&mut self, own: Vector) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        let part = own.part;
        self.use_lanes(Lanes {
            kind: Kind::Unsigned,
            bits: 64,
            count: part.bytes() / 8,
        });
        self.helper(own, "from_bits", (&ty, "u64 bits"), |_, code| {
            let flags = part.ints();
            code.line(&format!("{ty} made;"));
            for index in 0..own.parts {
                let from = format!("(bits >> {})", index * part.len());
                let made = match part.count {
                    0 => format!("({})-(i64)({from} & 1)", flags.ty()),
                    count => {
                        // As many bits as a lane has go to each of the lanes that these are for.
                        let each: Vec<String> =
                            (0..count).map(|lane| format!("1ull << {}", lane % part.bits)).collect();
                        let weights = format!("(({}){{{}}})", flags.ty(), each.join(", "));
                        let spread = match count <= part.bits {
                            true => flags.all(&from),
                            false => {
                                let ones = u64::MAX / (u64::MAX >> (64 - part.bits));
                                let lowest = u64::MAX >> (64 - part.bits);
                                let words = (0..(part.bytes() / 8)).map(|word| {
                                    let first = ((word * (64 / part.bits)) / part.bits) * part.bits;
                                    format!("(({from} >> {first}) & {lowest}ull) * {ones}ull")
                                });
                                let words: Vec<String> = words.collect();
                                format!("(({})(u64x{}){{{}}})", flags.ty(), part.bytes() / 8, words.join(", "))
                            }
                        };
                        flags.test(&format!("({spread} & {weights})"), "!=", &flags.number(0))
                    }
                };
                code.line(&format!("made.p[{index}] = {};", part.cast(&made)));
            }
            code.line("return made;");
            Ok(())
        })
    }
}
