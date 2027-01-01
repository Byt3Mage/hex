//! What each instruction set knows, and blocks for all of them, through the C back end. Where
//! clang is installed, its assembler reads them, and where qemu is too, they run.

use std::{collections::BTreeSet, process::Command};

use super::{Bank, isa};
use crate::{
    bodies::tests::file_for,
    c::{self, Fault, ROUTINE_FLAGS, Written, flags, link_flags, triple},
    library::tests::add_library,
    target::{Arch, Os, Target},
};

/// The program `text`, which uses no library, as C for any processor of `arch`.
fn written(arch: Arch, text: &str) -> Result<Written, Vec<Fault>> {
    written_for(Target::new(arch, Os::Linux), text)
}

fn written_for(target: Target, text: &str) -> Result<Written, Vec<Fault>> {
    let mut p = file_for(target, text);
    let base = add_library(&mut p.db, "base");
    p.db.add_dependency(p.app, base).expect("no cycle");
    let found = p.db.diagnostics(p.app);
    let found: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
    assert!(found.is_empty(), "{found:?}");
    let program = p.db.program(p.app).expect("it has no errors");
    c::write(&mut p.db, &program)
}

/// The instructions of `block` as the assembler reads them, each on a line.
fn assembled(arch: Arch, block: &str) -> Vec<String> {
    let text = format!(
        "static WORDS: [u32; 4] = [1, 2, 3, 4]; const SIZE: usize = 8;\n\
         #[naked] pub extern \"C\" fn named() {{ unsafe {{ asm {} {{\n{block}\n}} }} }}",
        arch.name()
    );
    let text = written(arch, &text).expect("it can be written").text;
    let start = text.find("    __asm__(").expect("the block is there");
    let end = start + text[start..].find(");\n#line").expect("it ends");
    let mut out = String::new();
    for (index, part) in text[start..end].split('"').enumerate() {
        out.push_str(if index % 2 == 1 { part } else { "" });
    }
    let lines = out.replace("\\012", ";").replace("\\n", ";");
    let lines = lines.split(';').map(|line| line.trim().to_string());
    lines
        .filter(|line| !line.is_empty() && !line.starts_with('.'))
        .collect()
}

/// Each line of `cases` is an instruction, and what the assembler reads after `=>`.
fn reads(arch: Arch, end: &str, cases: &str) {
    let mut block = String::new();
    let mut expected = Vec::new();
    for case in cases.lines().map(str::trim).filter(|case| !case.is_empty()) {
        let (from, to) = case.split_once("=>").unwrap_or((case, case));
        block.push_str(from.trim());
        block.push_str(if from.trim().ends_with(':') { "\n" } else { ";\n" });
        expected.push(to.trim().to_string());
    }
    block.push_str(&format!("{end};"));
    expected.push(end.to_string());
    assert_eq!(assembled(arch, &block), expected);
}

// rule: 14.8.1, 14.8.3
#[test]
fn x86_64_is_written() {
    reads(
        Arch::X86_64,
        "ret",
        "
        mov rax, [rdi + (rcx * 8) + 16] => mov rax, [rdi + rcx*8 + 16]
        mov rax, [rdi + 8 * rcx - (SIZE * 2)] => mov rax, [rdi + rcx*8 - 16]
        mov rax, [rdi + 4 - 4] => mov rax, [rdi + 0]
        inc [rdi + 8]: u32 => inc dword ptr [rdi + 8]
        movups xmm0, [rdi]: [u8; 16] => movups xmm0, xmmword ptr [rdi]
        mov rax, fs:[0] => mov rax, fs:[0]
        mov rax, -5
        mov rax, 0xFFFF_FFFF_FFFF_FFFF => mov rax, 18446744073709551615
        mov eax, (0xF << 28) => mov eax, 4026531840
        lock add [rdi]: u64, 1 => lock add qword ptr [rdi], 1
        rep movsb
        vaddps zmm1{k1}{z}, zmm2, [rax]{1to16}
        vaddps zmm1{k2}, zmm2, zmm3, {rn-sae}
        fxch st(1)
        again: => 200000:
        jne again => jne 200000b
        jmp out => jmp 200001f
        lea rax, [rip + WORDS + 4] => lea rax, [rip + s0_WORDS + 4]
        out: => 200001:
        and rax, r10
        ",
    );
}

// rule: 14.8.1, 14.8.3
#[test]
fn aarch64_is_written() {
    reads(
        Arch::Aarch64,
        "ret",
        "
        add x0, x1, 5 => add x0, x1, #5
        add x0, x1, w2, uxtw 2 => add x0, x1, w2, uxtw #2
        ldr x0, [x1 + (x2 * 8)] => ldr x0, [x1, x2, lsl #3]
        ldr x0, [x1 + x2] => ldr x0, [x1, x2]
        ldr x0, [x1 + SIZE + 8] => ldr x0, [x1, #16]
        str x0, [sp - 16]! => str x0, [sp, #-16]!
        ldr x0, [sp], 16 => ldr x0, [sp], #16
        add v0.4s, v1.4s, v2.4s
        ld2 {v0.16b, v1.16b}, [x0]
        ld1 {v0.4s - v3.4s}, [x0] => ld1 {v0.4s-v3.4s}, [x0]
        st1 {v0.s}[1], [x0]
        mov w0, v3.s[2]
        csel x0, x1, xzr, eq
        mrs x0, midr_el1
        dmb ish
        svc 0 => svc #0
        again: => 200000:
        b.eq again => b.eq 200000b
        tbz x1, 3, again => tbz x1, #3, 200000b
        adr x0, WORDS => adr x0, s0_WORDS
        ",
    );
}

// rule: 14.8.1, 14.8.3
#[test]
fn arm_is_written() {
    reads(
        Arch::Arm,
        "bx lr",
        "
        orr r1, r1, (0xF << 20) => orr r1, r1, #15728640
        ldr r1, [r0 + 4]! => ldr r1, [r0, #4]!
        ldr r1, [r0], 4 => ldr r1, [r0], #4
        ldr r1, [r0 + r2 * 4] => ldr r1, [r0, r2, lsl #2]
        push {r4 - r7, lr} => push {r4-r7, lr}
        ldm r0!, {r1, r2}
        add r0, r1, r2, lsl 3 => add r0, r1, r2, lsl #3
        cpsid if
        mrs r0, PRIMASK
        vadd.f32 s0, s1, s2
        it eq
        moveq r0, 1 => moveq r0, #1
        mrc p15, 0, r0, c1, c0, 0 => mrc p15, #0, r0, c1, c0, #0
        done: => 200000:
        b.n done => b.n 200000b
        ",
    );
}

// rule: 14.8.1, 14.8.3
#[test]
fn riscv_is_written() {
    for arch in [Arch::Riscv32, Arch::Riscv64] {
        reads(
            arch,
            "ret",
            "
            lw a0, [a1 + 8] => lw a0, 8(a1)
            sw a0, [sp] => sw a0, 0(sp)
            amoadd.w.aqrl a0, a1, [a2] => amoadd.w.aqrl a0, a1, 0(a2)
            fence rw, w
            csrr a0, mstatus
            li a0, -8
            la a0, WORDS => la a0, s0_WORDS
            fadd.s fa0, fa1, fa2, rtz
            again: => 200000:
            bnez a0, again => bnez a0, 200000b
            and a0, a1, a2
            ",
        );
    }
}

/// Whether the text of `source`, which is C, can be a program for `own` that gives 0, with
/// what C calls on its own in `routines`. It is not asked where a tool for that is missing.
pub(crate) fn runs(own: Target, name: &str, source: &str, routines: &str) {
    let arch = own.arch;
    let target = triple(own);
    let emulator: &[&str] = match arch {
        Arch::X86_64 => &[],
        Arch::Aarch64 => &["qemu-aarch64"],
        Arch::Arm => &["qemu-arm", "-cpu", "cortex-m7"],
        Arch::Riscv32 => &["qemu-riscv32"],
        Arch::Riscv64 => &["qemu-riscv64"],
        Arch::Spirv => unreachable!("a shader is no program"),
    };
    let base = std::env::temp_dir().join(format!("hex_asm_{}_{name}_{}", std::process::id(), arch.name()));
    let file = base.with_extension("c");
    std::fs::write(&file, source).expect("a file can be written");
    let (apart, object) = (base.with_extension("r.c"), base.with_extension("o"));
    std::fs::write(&apart, routines).expect("a file can be written");
    let mut command = Command::new("clang");
    command
        .arg(format!("--target={target}"))
        .args(flags(own))
        .args(ROUTINE_FLAGS);
    let built = command.arg("-o").args([&object, &apart]).output();
    let has_routines = built.is_ok_and(|built| {
        let said = String::from_utf8_lossy(&built.stderr);
        assert!(
            built.status.success() || said.contains("unable to create target"),
            "{}: {said}",
            arch.name()
        );
        built.status.success()
    });
    for level in ["-O0", "-O2"] {
        let clang = |last: &[&str]| {
            let mut command = Command::new("clang");
            command.arg(format!("--target={target}")).args(flags(own));
            command.args(link_flags(own, &BTreeSet::new()));
            command.args([level, "-fuse-ld=lld", "-o"]);
            command.args([&base, &file]).args(last).output().ok()
        };
        let Some(built) = clang(&["-c"]) else { break };
        let said = String::from_utf8_lossy(&built.stderr);
        // Some builds of clang are for few targets.
        if said.contains("unable to create target") {
            break;
        }
        assert!(built.status.success(), "{}: {said}", arch.name());
        let object = object.to_string_lossy();
        if !has_routines {
            continue;
        }
        let Some(linked) = clang(&[&object]) else { continue };
        let said = String::from_utf8_lossy(&linked.stderr);
        if said.contains("invalid linker name") {
            continue;
        }
        assert!(linked.status.success(), "{} {level}: {said}", arch.name());
        let ran = match emulator {
            [] if cfg!(all(target_arch = "x86_64", target_os = "linux")) => Command::new(&base).status(),
            [] => continue,
            [emulator, more @ ..] => Command::new(emulator).args(more).arg(&base).status(),
        };
        if let Ok(status) = ran {
            assert_eq!(status.code(), Some(0), "{} {level}", arch.name());
        }
    }
    for file in [&file, &base, &apart, &object] {
        let _ = std::fs::remove_file(file);
    }
}

/// A program for each instruction set. Each `main_part` gives 0 when all is right, and what
/// comes first runs it and ends the process with that.
const PROGRAMS: &[(Arch, &str)] = &[
    (
        Arch::X86_64,
        r#"
        #[naked, unsafe(export_name("_start"))] pub extern "C" fn start(): never { unsafe { asm x86_64 {
            and rsp, -16;
            call main_part;
            mov edi, eax;
            mov eax, 231;
            syscall;
            ud2;
        } } }
        static WORDS: [u32; 4] = [10, 20, 30, 40];
        fn third(): u32 { r: u32; unsafe { asm x86_64 [p: _, r: mut r] { lea p, [rip + WORDS]; mov r, [p + 8]; } } r }
        fn sum(a: u32, b: f64): f64 { mut b := b; unsafe { asm x86_64 [a: a, b: mut b, xmm2: _] { cvtsi2sd xmm2, a; addsd b, xmm2; } } b }
        fn count(n: u32): u32 { mut n := n; mut r: u32 = 0; unsafe { asm x86_64 [n: mut n, r: mut r] { top: add r, 2; dec n; jnz top; } } r }
        fn less(x: i8): i32 { r: i32; unsafe { asm x86_64 [x: x, r: mut r] { movsx r, x; sub r, 1; } } r }
        "#,
    ),
    (
        Arch::Aarch64,
        r#"
        #[naked, unsafe(export_name("_start"))] pub extern "C" fn start(): never { unsafe { asm aarch64 {
            bl main_part;
            mov x8, 94;
            svc 0;
            udf 0;
        } } }
        static WORDS: [u32; 4] = [10, 20, 30, 40];
        fn third(): u32 { r: u32; unsafe { asm aarch64 [p: _, r: mut r] { adr p, WORDS; ldr r, [p + 8]; } } r }
        fn sum(a: u32, b: f64): f64 { mut b := b; unsafe { asm aarch64 [a: a, b: mut b, d9: _] { ucvtf d9, a; fadd b, b, d9; } } b }
        fn count(n: u32): u32 { mut n := n; mut r: u32 = 0; unsafe { asm aarch64 [n: mut n, x20: mut r] { top: add w20, w20, 2; subs n, n, 1; b.ne top; } } r }
        fn less(x: i8): i32 { r: i32; unsafe { asm aarch64 [x: x, r: mut r] { sub r, x, 1; } } r }
        "#,
    ),
    (
        Arch::Arm,
        r#"
        #[naked, unsafe(export_name("_start"))] pub extern "C" fn start(): never { unsafe { asm arm {
            bl main_part;
            mov r7, 248;
            svc 0;
            udf 0;
        } } }
        static WORDS: [u32; 4] = [10, 20, 30, 40];
        fn third(): u32 { r: u32; unsafe { asm arm [p: _, r: mut r] { movw p, 2; ldr r, [pc + 4]; b past; nop; nop; past: movw r, 30; } } r }
        fn sum(a: u32, b: f64): f64 { mut b := b; unsafe { asm arm [s4: a, b: mut b, d9: _] { vcvt.f64.u32 d9, s4; vadd.f64 b, b, d9; } } b }
        fn count(n: u32): u32 { mut n := n; mut r: u32 = 0; unsafe { asm arm [n: mut n, r11: mut r] { top: add r11, r11, 2; subs n, n, 1; bne top; } } r }
        fn less(x: i8): i32 { r: i32; unsafe { asm arm [x: x, r: mut r] { sub r, x, 1; } } r }
        "#,
    ),
    (
        Arch::Riscv64,
        r#"
        #[naked, unsafe(export_name("_start"))] pub extern "C" fn start(): never { unsafe { asm riscv64 {
            call main_part;
            li a7, 94;
            ecall;
            unimp;
        } } }
        static WORDS: [u32; 4] = [10, 20, 30, 40];
        fn third(): u32 { r: u32; unsafe { asm riscv64 [p: _, r: mut r] { la p, WORDS; lw r, [p + 8]; } } r }
        fn sum(a: u32, b: f64): f64 { mut b := b; unsafe { asm riscv64 [a: a, b: mut b, fs3: _] { fcvt.d.wu fs3, a; fadd.d b, b, fs3; } } b }
        fn count(n: u32): u32 { mut n := n; mut r: u32 = 0; unsafe { asm riscv64 [n: mut n, s1: mut r] { top: addi s1, s1, 2; addi n, n, -1; bnez n, top; } } r }
        fn less(x: i8): i32 { r: i32; unsafe { asm riscv64 [x: x, r: mut r] { addi r, x, -1; } } r }
        "#,
    ),
];

/// Runs the program `text` for `arch` on each kind of processor, or only on those with an `f64`.
/// One for `riscv64` is one for `riscv32` too.
fn runs_everywhere(arch: Arch, name: &str, needs_f64: bool, text: &str) {
    let processors: &[&str] = match arch {
        Arch::X86_64 => &["x86-64"],
        Arch::Aarch64 => &["armv8-a"],
        Arch::Riscv64 => &["rv64gc"],
        Arch::Arm => &["cortex-m3", "cortex-m4", "cortex-m7"],
        Arch::Riscv32 => &["rv32imac", "rv32imafc", "rv32gc"],
        Arch::Spirv => unreachable!("a shader has no processor"),
    };
    for processor in processors {
        let target = Target::new(arch, Os::Linux);
        let target = target.for_processor(processor).expect("there is one");
        if needs_f64 && !target.has_float(8) {
            continue;
        }
        let Written { text, routines, .. } = written_for(target, text).unwrap_or_else(|faults| panic!("{faults:#?}"));
        runs(target, &format!("{name}_{processor}"), &text, &routines);
    }
    if arch == Arch::Riscv64 {
        runs_everywhere(
            Arch::Riscv32,
            name,
            needs_f64,
            &text.replace("asm riscv64", "asm riscv32"),
        );
    }
}

// rule: 14.8.4, 14.8.5, 14.8.6, 14.8.8
#[test]
fn blocks_run_for_each_instruction_set() {
    let check = "
        #[unsafe(export_name(\"main_part\"))] pub extern \"C\" fn main_part(): i32 {
            if third() != 30 { return 1; }
            if sum(3, 1.5) != 4.5 { return 2; }
            if count(5) != 10 { return 3; }
            if less(-7) != -8 { return 4; }
            0
        }";
    for &(arch, text) in PROGRAMS {
        runs_everywhere(arch, "all", true, &format!("{text}\n{check}"));
    }
}

/// What the compiler computes is what each processor does, with instructions of its own or with
/// `Written::routines`.
// rule: 14.2.1, 14.3.2, 12.4.2
#[test]
fn numbers_and_pointers_on_each_processor() {
    let check = include_str!("../c/cases/numbers.hxl");
    for &(arch, text) in PROGRAMS {
        runs_everywhere(arch, "numbers", false, &format!("{text}\n{check}"));
    }
}

// rule: 11.5.8, 14.1.13
#[test]
fn lists_on_each_processor() {
    let check = include_str!("../library/cases/own_memory.hxl");
    for &(arch, text) in PROGRAMS {
        runs_everywhere(arch, "lists", false, &format!("{text}\n{check}"));
    }
}

/// A program without any library asks for them, by large copies and by floats.
// rule: 14.3.2
#[test]
fn routines_for_each_instruction_set() {
    let check = "
        struct Large { a: [u64; 300], b: [u8; 77] }
        impl Copy for Large {}
        #[inline(never)] fn turned(x: &mut Large, y: &Large, at: usize) { *x = *y; x.a[at] += 1; x.b[at] = 9; }
        #[inline(never)] fn floats(x: f64, y: f64): [f64; 7] {
            [x.floor(), x.ceil(), x.trunc(), x.round(), x % y, x.mul_add(y, 0.1), x.sqrt()]
        }
        #[inline(never)] fn small(x: f32, y: f32): [f32; 7] {
            [x.floor(), x.ceil(), x.trunc(), x.round(), x % y, x.mul_add(y, 0.1), x.sqrt()]
        }
        const FLOATS: [f64; 7] = floats(1234.5678, -3.7);
        const SMALL: [f32; 7] = small(1234.5, -3.7);
        #[unsafe(export_name(\"main_part\"))] pub extern \"C\" fn main_part(): i32 {
            mut one := Large { a: [7 ** 300], b: [8 ** 77] };
            mut two := Large { a: [0 ** 300], b: [0 ** 77] };
            for i in 0usize..70 { turned(&mut two, &one, i); turned(&mut one, &two, i + 1); }
            if (one.a[5] != 9) or (one.a[299] != 7) or (one.b[70] != 9) or (one.b[76] != 8) { return 1; }
            if floats(1234.5678, -3.7) != FLOATS { return 2; }
            if small(1234.5, -3.7) != SMALL { return 3; }
            0
        }";
    for &(arch, text) in PROGRAMS {
        runs_everywhere(arch, "routines", true, &format!("{text}\n{check}"));
    }
}

// rule: 14.8.2
#[test]
fn a_block_for_another_instruction_set() {
    let text = "fn f() { unsafe { asm arm { nop; } } }\n#[unsafe(export_name(\"g\"))] pub fn g() { f(); }";
    let faults = written(Arch::X86_64, text).expect_err("it is for another");
    let what: Vec<&str> = faults.iter().map(|fault| fault.what.as_str()).collect();
    assert_eq!(
        what,
        [
            "an assembly block for `arm` is reached in a program for `x86_64`; choose one with `comptime if` on `core::target::ARCH`"
        ]
    );
    assert_eq!(faults[0].within, "`app::f` at app.hxl:1");
    // One that nothing reaches is no matter.
    let text = "pub fn f() { unsafe { asm arm { nop; } } }";
    assert!(written(Arch::X86_64, text).is_ok());
}

// rule: 14.8.4
#[test]
fn registers_have_parts() {
    let same = |set: &str, names: &[&str]| {
        let isa = isa(set).expect("there is one");
        let regs: Vec<_> = names
            .iter()
            .map(|name| isa.register(name).expect("it is a register"))
            .collect();
        assert!(regs.iter().all(|reg| reg.overlaps(regs[0])), "{names:?}");
    };
    same("x86_64", &["rax", "eax", "ax", "al", "ah"]);
    same("x86_64", &["r10", "r10d", "r10w", "r10b"]);
    same("x86_64", &["xmm3", "ymm3", "zmm3"]);
    same("aarch64", &["x30", "w30", "lr"]);
    same("aarch64", &["v3", "q3", "d3", "s3", "h3", "b3"]);
    same("arm", &["q1", "d2", "s5"]);
    same("riscv32", &["x8", "s0", "fp"]);
    same("riscv64", &["f10", "fa0"]);
    let arm = isa("arm").expect("there is one");
    let [d1, s4] = ["d1", "s4"].map(|name| arm.register(name).expect("it is a register"));
    assert!(!d1.overlaps(s4));
    for name in ["r16", "x07", "xmm32", "rex", "", "r"] {
        assert_eq!(isa("x86_64").and_then(|isa| isa.register(name)), None, "{name}");
    }
    // What the compiler may choose is what a program may bind.
    for set in super::ISAS {
        for bank in [Bank::General, Bank::Vector] {
            for &first in set.free(bank) {
                let reg = super::Reg::new(bank, first, 4);
                assert!(set.kept(reg).is_none() && !set.in_c(reg).is_empty(), "{reg:?}");
                assert_eq!(
                    set.register(&set.view(reg, 4)).map(|own| own.first),
                    Some(first),
                    "{reg:?}"
                );
            }
        }
    }
}

// rule: 14.8.8
#[test]
fn how_a_naked_function_ends() {
    let leaves = |arch: Arch, inst: &str| {
        let text = format!(
            "#[naked] pub extern \"C\" fn f() {{ unsafe {{ asm {} {{ top: {inst}; }} }} }}",
            arch.name()
        );
        let mut p = file_for(Target::HOST, &text);
        p.db.diagnostics(p.app).is_empty()
    };
    let cases: [(Arch, &[&str], &[&str]); 4] = [
        (
            Arch::X86_64,
            &["ret", "jmp top", "jmp rax", "iretq", "ud2"],
            &["nop", "je top", "call rax", "syscall", "hlt"],
        ),
        (
            Arch::Aarch64,
            &["ret", "b top", "br x3", "eret"],
            &["nop", "b.eq top", "bl 4", "cbz x0, top", "svc 0"],
        ),
        (
            Arch::Arm,
            &[
                "bx lr",
                "b.n top",
                "pop {r4, pc}",
                "mov pc, lr",
                "ldr pc, [r0]",
                "subs pc, lr, 4",
                "ldmia sp!, {r4, pc}",
            ],
            &[
                "nop",
                "bxeq lr",
                "beq top",
                "popeq {r4, pc}",
                "moveq pc, lr",
                "ldrne pc, [r0]",
                "push {r4, lr}",
                "cmp pc, r0",
                "pop {r4}",
            ],
        ),
        (
            Arch::Riscv64,
            &["ret", "j top", "jal zero, top", "mret"],
            &["nop", "jal ra, top", "bnez a0, top", "ecall"],
        ),
    ];
    for (arch, ends, goes_on) in cases {
        for inst in ends {
            assert!(leaves(arch, inst), "{inst}");
        }
        for inst in goes_on {
            assert!(!leaves(arch, inst), "{inst}");
        }
    }
}
