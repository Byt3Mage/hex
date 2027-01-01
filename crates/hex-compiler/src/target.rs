//! What a program is compiled for (spec 14.1). `core::target` tells the program.

/// The number of each is the one that `core::target` reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    X86_64,
    Aarch64,
    Arm,
    Riscv32,
    Riscv64,
    /// A GPU, which only shaders are for (spec 14.9)
    Spirv,
}

/// The number of each is the one that `core::target` reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Os {
    Linux,
    Windows,
    Macos,
    Openbsd,
    /// None at all
    Freestanding,
}

impl Arch {
    /// The size of a pointer, and so of `usize`
    pub const fn word_bytes(self) -> u64 {
        match self {
            Arch::X86_64 | Arch::Aarch64 | Arch::Riscv64 => 8,
            Arch::Arm | Arch::Riscv32 | Arch::Spirv => 4,
        }
    }

    /// As the source writes it
    pub fn name(self) -> &'static str {
        match self {
            Arch::X86_64 => "x86_64",
            Arch::Aarch64 => "aarch64",
            Arch::Arm => "arm",
            Arch::Riscv32 => "riscv32",
            Arch::Riscv64 => "riscv64",
            Arch::Spirv => "spirv",
        }
    }
}

impl Os {
    const ALL: [Os; 5] = [Os::Linux, Os::Windows, Os::Macos, Os::Openbsd, Os::Freestanding];

    /// As the source, the manifest, and the command write it
    pub fn name(self) -> &'static str {
        match self {
            Os::Linux => "linux",
            Os::Windows => "windows",
            Os::Macos => "macos",
            Os::Openbsd => "openbsd",
            Os::Freestanding => "none",
        }
    }

    /// The system `name`, or `None` when there is none
    pub fn named(name: &str) -> Option<Os> {
        Os::ALL.into_iter().find(|os| os.name() == name)
    }
}

/// What a program can be built for (spec 14.1.12).
const TARGETS: [Target; 10] = [
    Target::new(Arch::X86_64, Os::Linux),
    Target::new(Arch::Aarch64, Os::Linux),
    Target::new(Arch::Riscv64, Os::Linux),
    Target::new(Arch::X86_64, Os::Windows),
    Target::new(Arch::Aarch64, Os::Windows),
    Target::new(Arch::X86_64, Os::Freestanding),
    Target::new(Arch::Aarch64, Os::Freestanding),
    Target::new(Arch::Riscv64, Os::Freestanding),
    Target::new(Arch::Arm, Os::Freestanding),
    Target::new(Arch::Riscv32, Os::Freestanding),
];

/// What only some processors of an instruction set have (spec 14.1.4).
struct Known {
    /// As the source writes it, and as C does
    name: &'static str,
    in_c: &'static str,
    archs: &'static [Arch],
    /// What every processor with it has too, by name. Each is a row before it.
    implies: &'static [&'static str],
    /// Whether it decides how functions are called, so that all of a program is for it or none
    is_whole: bool,
}

const X86: &[Arch] = &[Arch::X86_64];
const ARM: &[Arch] = &[Arch::Aarch64];
/// Those that only some of their processors have floats for
const SMALL: &[Arch] = &[Arch::Arm, Arch::Riscv32];

const fn known(
    name: &'static str,
    in_c: &'static str,
    archs: &'static [Arch],
    implies: &'static [&'static str],
) -> Known {
    Known { name, in_c, archs, implies, is_whole: false }
}

/// One that all of a program is for or none
const fn whole(
    name: &'static str,
    in_c: &'static str,
    archs: &'static [Arch],
    implies: &'static [&'static str],
) -> Known {
    Known {
        is_whole: true,
        ..known(name, in_c, archs, implies)
    }
}

/// The number of each row is that of the variant of `core::target::Feature` with its name.
///
/// # How to add a feature
///
/// Add a row at the end, a variant there, and how it is found: in `native` for the machine of
/// the compiler, and for that of a program in `core::cpu` or in each `std::sys`.
#[rustfmt::skip]
const KNOWN: &[Known] = &[
    known("sse3", "sse3", X86, &[]),
    known("ssse3", "ssse3", X86, &["sse3"]),
    known("sse4_1", "sse4.1", X86, &["ssse3"]),
    known("sse4_2", "sse4.2", X86, &["sse4_1"]),
    known("popcnt", "popcnt", X86, &[]),
    known("lzcnt", "lzcnt", X86, &[]),
    known("bmi1", "bmi", X86, &[]),
    known("bmi2", "bmi2", X86, &[]),
    known("movbe", "movbe", X86, &[]),
    known("pclmulqdq", "pclmul", X86, &[]),
    known("aes", "aes", &[Arch::X86_64, Arch::Aarch64], &[]),
    known("avx", "avx", X86, &["sse4_2"]),
    known("f16c", "f16c", X86, &["avx"]),
    known("fma", "fma", X86, &["avx"]),
    known("avx2", "avx2", X86, &["avx"]),
    known("avx512f", "avx512f", X86, &["avx2", "f16c", "fma"]),
    known("avx512cd", "avx512cd", X86, &["avx512f"]),
    known("avx512bw", "avx512bw", X86, &["avx512f"]),
    known("avx512dq", "avx512dq", X86, &["avx512f"]),
    known("avx512vl", "avx512vl", X86, &["avx512f"]),
    known("sha2", "sha2", ARM, &[]),
    known("crc", "crc", ARM, &[]),
    known("lse", "lse", ARM, &[]),
    known("dotprod", "dotprod", ARM, &[]),
    whole("fp32", "fp32", SMALL, &[]),
    whole("fp64", "fp64", SMALL, &["fp32"]),
];

/// The processors that a program can be for, and what each has at least. The first of each
/// instruction set is what all its processors have.
const PROCESSORS: &[(&str, Arch, &[&str])] = &[
    ("x86-64", Arch::X86_64, &[]),
    ("x86-64-v2", Arch::X86_64, &["sse4_2", "popcnt"]),
    (
        "x86-64-v3",
        Arch::X86_64,
        &["avx2", "fma", "f16c", "bmi1", "bmi2", "lzcnt", "movbe", "popcnt"],
    ),
    (
        "x86-64-v4",
        Arch::X86_64,
        &[
            "avx512cd", "avx512bw", "avx512dq", "avx512vl", "bmi1", "bmi2", "lzcnt", "movbe", "popcnt",
        ],
    ),
    ("armv8-a", Arch::Aarch64, &[]),
    ("armv8.1-a", Arch::Aarch64, &["crc", "lse"]),
    ("armv8.4-a", Arch::Aarch64, &["crc", "lse", "dotprod"]),
    ("rv64gc", Arch::Riscv64, &[]),
    ("cortex-m3", Arch::Arm, &[]),
    ("cortex-m4", Arch::Arm, &["fp32"]),
    ("cortex-m33", Arch::Arm, &["fp32"]),
    ("cortex-m7", Arch::Arm, &["fp64"]),
    ("rv32imac", Arch::Riscv32, &[]),
    ("rv32imafc", Arch::Riscv32, &["fp32"]),
    ("rv32gc", Arch::Riscv32, &["fp64"]),
];

/// Features of a processor, each with all that it implies
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Features(u64);

impl Features {
    pub const NONE: Features = Features(0);

    /// The feature `name`, or `None` when there is none
    pub fn named(name: &str) -> Option<Features> {
        let at = KNOWN.iter().position(|known| known.name == name)?;
        let implied = KNOWN[at].implies.iter().filter_map(|name| Features::named(name));
        Some(implied.fold(Features(1 << at), Features::and))
    }

    fn all_named<'a>(names: impl IntoIterator<Item = &'a str>) -> Features {
        names
            .into_iter()
            .filter_map(Features::named)
            .fold(Features::NONE, Features::and)
    }

    pub fn and(self, other: Features) -> Features {
        Features(self.0 | other.0)
    }

    /// Those that `other` lacks
    pub fn without(self, other: Features) -> Features {
        Features(self.0 & !other.0)
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// A bit for each, by its number
    pub fn bits(self) -> u64 {
        self.0
    }

    fn rows(self) -> impl Iterator<Item = &'static Known> {
        KNOWN
            .iter()
            .enumerate()
            .filter(move |(at, _)| (self.0 >> at) & 1 == 1)
            .map(|(_, known)| known)
    }

    /// As the source writes them, without those that another one of them implies
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        let is_implied = move |name| self.rows().any(|known| known.implies.contains(&name));
        self.rows()
            .map(|known| known.name)
            .filter(move |name| !is_implied(name))
    }

    /// As C writes them
    pub fn names_in_c(self) -> impl Iterator<Item = &'static str> {
        self.rows().map(|known| known.in_c)
    }

    /// The first that decides how functions are called
    pub fn whole(self) -> Option<&'static str> {
        self.rows().find(|known| known.is_whole).map(|known| known.name)
    }

    /// Those that no processor with this instruction set has
    pub fn not_of(self, arch: Arch) -> Features {
        let foreign = self.rows().filter(|known| !known.archs.contains(&arch));
        Features::all_named(foreign.map(|known| known.name))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub arch: Arch,
    pub os: Os,
    /// What every processor has that the program runs on, beside what all with this instruction
    /// set have
    pub features: Features,
}

impl Target {
    /// Any processor with this instruction set
    pub const fn new(arch: Arch, os: Os) -> Target {
        Target { arch, os, features: Features::NONE }
    }

    /// What the shaders of every program are for
    pub const SHADERS: Target = Target::new(Arch::Spirv, Os::Freestanding);

    /// What the compiler itself runs on
    pub const HOST: Target = Target::new(
        if cfg!(target_arch = "aarch64") { Arch::Aarch64 } else { Arch::X86_64 },
        if cfg!(windows) {
            Os::Windows
        } else if cfg!(target_os = "macos") {
            Os::Macos
        } else if cfg!(target_os = "openbsd") {
            Os::Openbsd
        } else {
            Os::Linux
        },
    );

    /// The target `name`, as `x86_64-linux`, for any processor. Otherwise the names that there
    /// are.
    pub fn named(name: &str) -> Result<Target, Vec<String>> {
        let found = TARGETS.into_iter().find(|target| target.name() == name);
        found.ok_or_else(|| TARGETS.map(Target::name).to_vec())
    }

    /// The instruction set and the system, whatever the processor
    pub fn name(self) -> String {
        format!("{}-{}", self.arch.name(), self.os.name())
    }

    /// The size of a pointer, and so of `usize`
    pub const fn word_bytes(self) -> u64 {
        self.arch.word_bytes()
    }

    pub const fn word_bits(self) -> u32 {
        (self.word_bytes() as u32) * 8
    }

    /// Whether every processor that the program is for has instructions for a float of `bytes`
    /// bytes. The others leave it to a library, which there is none of.
    pub fn has_float(self, bytes: u64) -> bool {
        let needs = Features::named(if bytes == 4 { "fp32" } else { "fp64" }).unwrap_or(Features::NONE);
        !needs.not_of(self.arch).is_empty() || needs.without(self.features).is_empty()
    }

    /// The most bytes that a type may take (spec 12.5.4)
    pub const fn most_bytes(self) -> u64 {
        u64::MAX >> (65 - self.word_bits())
    }

    /// Whether it is this machine, or another with the same instruction set and system.
    pub fn is_host(self) -> bool {
        (self.arch == Target::HOST.arch) && (self.os == Target::HOST.os)
    }

    /// The same for the processor `name`, where `native` is that of this machine. Otherwise the
    /// names that there are.
    pub fn for_processor(self, name: &str) -> Result<Target, Vec<&'static str>> {
        let is_native = self.arch == Target::HOST.arch;
        if (name == "native") && is_native {
            return Ok(Target { features: native(), ..self });
        }
        let own = || PROCESSORS.iter().filter(|(_, arch, _)| *arch == self.arch);
        match own().find(|(known, ..)| *known == name) {
            Some((.., features)) => {
                let features = Features::all_named(features.iter().copied());
                Ok(Target { features, ..self })
            }
            None => {
                let native = is_native.then_some("native");
                Err(own().map(|(name, ..)| *name).chain(native).collect())
            }
        }
    }
}

/// The features of this machine
fn native() -> Features {
    let found = found();
    Features::all_named(found.iter().filter(|(_, is_there)| *is_there).map(|(name, _)| *name))
}

#[cfg(target_arch = "x86_64")]
fn found() -> [(&'static str, bool); 20] {
    use std::arch::is_x86_feature_detected;
    [
        ("sse3", is_x86_feature_detected!("sse3")),
        ("ssse3", is_x86_feature_detected!("ssse3")),
        ("sse4_1", is_x86_feature_detected!("sse4.1")),
        ("sse4_2", is_x86_feature_detected!("sse4.2")),
        ("popcnt", is_x86_feature_detected!("popcnt")),
        ("lzcnt", is_x86_feature_detected!("lzcnt")),
        ("bmi1", is_x86_feature_detected!("bmi1")),
        ("bmi2", is_x86_feature_detected!("bmi2")),
        ("movbe", is_x86_feature_detected!("movbe")),
        ("pclmulqdq", is_x86_feature_detected!("pclmulqdq")),
        ("aes", is_x86_feature_detected!("aes")),
        ("avx", is_x86_feature_detected!("avx")),
        ("f16c", is_x86_feature_detected!("f16c")),
        ("fma", is_x86_feature_detected!("fma")),
        ("avx2", is_x86_feature_detected!("avx2")),
        ("avx512f", is_x86_feature_detected!("avx512f")),
        ("avx512cd", is_x86_feature_detected!("avx512cd")),
        ("avx512bw", is_x86_feature_detected!("avx512bw")),
        ("avx512dq", is_x86_feature_detected!("avx512dq")),
        ("avx512vl", is_x86_feature_detected!("avx512vl")),
    ]
}

#[cfg(target_arch = "aarch64")]
fn found() -> [(&'static str, bool); 5] {
    use std::arch::is_aarch64_feature_detected;
    [
        ("aes", is_aarch64_feature_detected!("aes")),
        ("sha2", is_aarch64_feature_detected!("sha2")),
        ("crc", is_aarch64_feature_detected!("crc")),
        ("lse", is_aarch64_feature_detected!("lse")),
        ("dotprod", is_aarch64_feature_detected!("dotprod")),
    ]
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn found() -> [(&'static str, bool); 0] {
    []
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bodies::tests::file, types::ty::Field};

    // rule: 14.1.4
    #[test]
    fn features_are_numbered_as_in_core() {
        let mut p = file("");
        let target = p.db.core_path(&["target", "Feature"]).expect("`core` has it");
        let fields = p.db.fields(target).fields.clone();
        let names: Vec<&str> = fields
            .iter()
            .map(|field| match field.name {
                Field::Named(name) => p.db.text(name),
                Field::Index(_) => "",
            })
            .collect();
        assert_eq!(names, KNOWN.iter().map(|known| known.name).collect::<Vec<_>>());
    }

    #[test]
    fn a_feature_has_what_it_implies() {
        let named = |name| Features::named(name).expect("it is one");
        assert!(named("sse3").and(named("avx")).without(named("fma")).is_empty());
        assert!(!named("fma").without(named("avx2")).is_empty());
        assert_eq!(named("avx512bw").names().collect::<Vec<_>>(), ["avx512bw"]);
        assert_eq!(named("aes").and(named("crc")).not_of(Arch::X86_64), named("crc"));
        for (at, known) in KNOWN.iter().enumerate() {
            for implied in known.implies {
                assert!(KNOWN[..at].iter().any(|before| before.name == *implied), "{implied}");
            }
        }
    }

    // rule: 14.1.12
    #[test]
    fn targets() {
        for target in TARGETS {
            assert_eq!(Target::named(&target.name()), Ok(target));
        }
        assert_eq!(
            Target::named("aarch64-none"),
            Ok(Target::new(Arch::Aarch64, Os::Freestanding))
        );
        assert_eq!(Target::named("arm64").expect_err("it is none").len(), TARGETS.len());
        assert!(Target::HOST.is_host() && !Target::new(Arch::Riscv32, Os::Linux).is_host());

        // They are numbered and named as in `core`, which has no name for none.
        let mut p = file("");
        for (path, own) in [
            (
                "Arch",
                [
                    Arch::X86_64,
                    Arch::Aarch64,
                    Arch::Arm,
                    Arch::Riscv32,
                    Arch::Riscv64,
                    Arch::Spirv,
                ]
                .map(|arch| arch.name())
                .to_vec(),
            ),
            ("Os", Os::ALL[..4].iter().map(|os| os.name()).collect()),
        ] {
            let def = p.db.core_path(&["target", path]).expect("`core` has it");
            let fields = p.db.fields(def).fields.clone();
            let names: Vec<Option<&str>> = fields
                .iter()
                .map(|field| match field.name {
                    Field::Named(name) => Some(p.db.text(name)),
                    Field::Index(_) => None,
                })
                .collect();
            assert_eq!(names, own.into_iter().map(Some).collect::<Vec<_>>());
        }
    }

    #[test]
    fn processors() {
        let host = Target::new(Arch::X86_64, Os::Linux);
        let third = host.for_processor("x86-64-v3").expect("it is one");
        assert!(
            Features::named("fma")
                .expect("it is one")
                .without(third.features)
                .is_empty()
        );
        assert_eq!(host.for_processor("x86-64"), Ok(host));
        let names = ["x86-64", "x86-64-v2", "x86-64-v3", "x86-64-v4", "native"];
        if Target::HOST.arch == Arch::X86_64 {
            assert_eq!(host.for_processor("armv8-a"), Err(names.to_vec()));
        }
        // No machine that the compiler runs on is one of these.
        let other = Target::new(Arch::Riscv64, Os::Linux);
        assert_eq!(other.for_processor("native"), Err(vec!["rv64gc"]));
        for (name, arch, features) in PROCESSORS {
            assert!(features.iter().all(|name| Features::named(name).is_some()), "{name}");
            assert!(
                Features::all_named(features.iter().copied()).not_of(*arch).is_empty(),
                "{name}"
            );
        }
    }
}
