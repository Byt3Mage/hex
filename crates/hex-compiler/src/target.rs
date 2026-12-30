//! What a program is compiled for (spec 14.1). `core::target` tells the program.

/// The number of each is the one that `core::target` reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    X86_64,
    Aarch64,
    Arm,
    Riscv32,
    Riscv64,
}

/// The number of each is the one that `core::target` reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Os {
    Linux,
    Windows,
    Macos,
    Openbsd,
    /// None at all
    Freestanding,
}

impl Arch {
    /// As the source writes it
    pub fn name(self) -> &'static str {
        match self {
            Arch::X86_64 => "x86_64",
            Arch::Aarch64 => "aarch64",
            Arch::Arm => "arm",
            Arch::Riscv32 => "riscv32",
            Arch::Riscv64 => "riscv64",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub arch: Arch,
    pub os: Os,
}

impl Target {
    /// What the compiler itself runs on
    pub const HOST: Target = Target {
        arch: if cfg!(target_arch = "aarch64") { Arch::Aarch64 } else { Arch::X86_64 },
        os: if cfg!(windows) {
            Os::Windows
        } else if cfg!(target_os = "macos") {
            Os::Macos
        } else if cfg!(target_os = "openbsd") {
            Os::Openbsd
        } else {
            Os::Linux
        },
    };
}
