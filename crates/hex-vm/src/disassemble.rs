//! Disassembler for a compiled `Program`.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
};
use core::fmt::Write;

use crate::{
    FnType, Function, Module, RelocTarget,
    instruction::{Instruction, Opcode, inst},
    word,
};

/// Operand shape per opcode — tells the disassembler how to decode + render.
#[derive(Clone, Copy)]
enum Shape {
    /// no operands (RET, HALT, UNREACHABLE, unknown opcodes)
    None,
    /// a              (THROW, MSIZE)
    A,
    /// a, b           (COPY, INOT, INEG, conversions, ...)
    AB,
    /// a, b, c        (ADD, bitwise, comparisons, MCOPY, ...)
    Abc,
    /// a, b, imm8 in c (ADDI/SUBI/MULI)
    Abi,
    /// a, b, c, then the word thrown on overflow (ADDO/.../UMULO)
    AbcWord,
    /// a, b, inline 64-bit constant in the following two words (ADDK/.../FDIVK)
    ABK,
    /// a, inline 64-bit constant in the following two words (LOADW)
    AK,
    /// a, data offset in the following word (DADDR)
    AData,
    /// a, bx as signed immediate (LOADI)
    AImmBx,
    /// a = dst, b = pointer, c = unsigned byte offset (LOAD*)
    Load,
    /// a = word, b = pointer, c = unsigned byte offset (STORE*)
    Store,
    /// a, bx as code target (JMP_T/JMP_F)
    ACondTarget,
    /// ax as code target (JMP)
    AxTarget,
    /// a = index reg, bx = case count; followed by default + bx target words (JTABLE)
    JTable,
    /// a = ret, bx = function id (CALL/TCALL)
    ACall,
    /// a = ret, b = reg holding fn id (CALLR/TCALLR)
    ACallR,
    /// cmp-branch: regs in b,c; the FOLLOWING word is the jump target (JEQ.. JFGE)
    CmpBranch,
    /// a = window base, b = argument count, c = return count; the following
    /// word is the syscall-table index (SYSCALL)
    Syscall,
}

/// Number of instruction words occupied by instruction `i` of the given shape.
#[inline]
fn width(shape: Shape, i: Instruction) -> usize {
    match shape {
        Shape::ABK | Shape::AK => 3,
        Shape::CmpBranch | Shape::AData | Shape::Syscall | Shape::AbcWord => 2,
        Shape::JTable => 2 + (inst::bx(i) as usize),
        _ => 1,
    }
}

fn shape_of(op: Opcode) -> Shape {
    use Shape::*;
    match op {
        Opcode::COPY
        | Opcode::INOT
        | Opcode::BNOT
        | Opcode::INEG
        | Opcode::FNEG
        | Opcode::ITOF
        | Opcode::UTOF
        | Opcode::FTOI
        | Opcode::FTOU
        | Opcode::F32TOF64
        | Opcode::F64TOF32
        | Opcode::SEXT8
        | Opcode::SEXT16
        | Opcode::SEXT32 => AB,

        Opcode::LOADI => AImmBx,
        Opcode::LOADW => AK,

        Opcode::DADDR => AData,

        Opcode::ADDI | Opcode::SUBI | Opcode::MULI => Abi,
        Opcode::ADDO | Opcode::SUBO | Opcode::MULO | Opcode::UADDO | Opcode::USUBO | Opcode::UMULO => AbcWord,
        Opcode::ADDK | Opcode::SUBK | Opcode::MULK | Opcode::FADDK | Opcode::FSUBK | Opcode::FMULK | Opcode::FDIVK => {
            ABK
        }

        Opcode::ADD
        | Opcode::SUB
        | Opcode::MUL
        | Opcode::SDIV
        | Opcode::SREM
        | Opcode::UDIV
        | Opcode::UREM
        | Opcode::AND
        | Opcode::OR
        | Opcode::XOR
        | Opcode::SHL
        | Opcode::LSHR
        | Opcode::ASHR
        | Opcode::FADD
        | Opcode::FSUB
        | Opcode::FMUL
        | Opcode::FDIV
        | Opcode::FREM
        | Opcode::EQ
        | Opcode::NE
        | Opcode::SLT
        | Opcode::SGT
        | Opcode::SLE
        | Opcode::SGE
        | Opcode::ULT
        | Opcode::UGT
        | Opcode::ULE
        | Opcode::UGE
        | Opcode::FEQ
        | Opcode::FNE
        | Opcode::FLT
        | Opcode::FGT
        | Opcode::FLE
        | Opcode::FGE
        | Opcode::MCOPY
        | Opcode::MFILL => Abc,

        Opcode::LOAD
        | Opcode::LOAD8S
        | Opcode::LOAD8U
        | Opcode::LOAD16S
        | Opcode::LOAD16U
        | Opcode::LOAD32S
        | Opcode::LOAD32U => Load,

        Opcode::STORE | Opcode::STORE8 | Opcode::STORE16 | Opcode::STORE32 => Store,

        Opcode::JMP => AxTarget,
        Opcode::JMP_T | Opcode::JMP_F => ACondTarget,
        Opcode::JTABLE => JTable,

        Opcode::JEQ
        | Opcode::JNE
        | Opcode::JSLT
        | Opcode::JSGT
        | Opcode::JSLE
        | Opcode::JSGE
        | Opcode::JULT
        | Opcode::JUGT
        | Opcode::JULE
        | Opcode::JUGE
        | Opcode::JFEQ
        | Opcode::JFNE
        | Opcode::JFLT
        | Opcode::JFGT
        | Opcode::JFLE
        | Opcode::JFGE => CmpBranch,

        Opcode::CALL | Opcode::TCALL | Opcode::FREF => ACall,
        Opcode::CALLR | Opcode::TCALLR => ACallR,
        Opcode::SYSCALL => Syscall,

        Opcode::THROW | Opcode::MSIZE => A,
        Opcode::RET | Opcode::HALT | Opcode::UNREACHABLE => None,

        _ => None,
    }
}

/// Disassemble a whole module into human-readable text, with reconstructed labels.
pub fn disassemble(module: &Module) -> String {
    let code = module.instructions();
    let labels = collect_labels(code); // pc -> "L{n}"
    let mut out = String::new();

    let _ = writeln!(out, "; module {}", module.name());

    let imports = module.imports();
    let _ = writeln!(out, "; imports ({})", imports.len());
    for (id, imp) in imports.iter().enumerate() {
        let _ = writeln!(out, ";   @{id} {}::{}", imp.module, imp.name);
    }

    let syscalls = module.syscalls();
    let _ = writeln!(out, "; syscalls ({})", syscalls.len());
    for (id, call) in syscalls.iter().enumerate() {
        let _ = writeln!(out, ";   !{id} {}", call.name);
    }

    let exports = module.exports();
    let _ = writeln!(out, "; exports ({})", exports.len());
    for exp in exports {
        let _ = writeln!(out, ";   {} = #{}", exp.name, exp.func);
    }

    let fns = module.functions();
    let _ = writeln!(out, "; functions ({})", fns.len());
    for (id, f) in fns.iter().enumerate() {
        let _ = writeln!(out, ";   #{id} {}", fmt_fn(module, f));
    }

    let _ = writeln!(out, "; data ({} bytes)", module.data().len());
    for r in module.relocations() {
        let _ = match r.target {
            RelocTarget::Data { offset } => writeln!(out, ";   data+{} = &data+{offset}", r.offset),
            RelocTarget::Function { function } => writeln!(out, ";   data+{} = #{function}", r.offset),
        };
    }

    let _ = writeln!(out, "; code ({} words)", code.len());

    let entry_fid = |pc: usize| -> Option<usize> {
        fns.iter()
            .position(|f| matches!(f.ty, FnType::Hxvm { entry_pc } if entry_pc == pc))
    };

    let mut pc = 0usize;
    while pc < code.len() {
        if let Some(fid) = entry_fid(pc) {
            let _ = writeln!(out, "\nfn #{fid}:");
        }
        if let Some(name) = labels.get(&pc) {
            let _ = writeln!(out, "{name}:");
        }

        let i = code[pc];
        let op = inst::op(i);
        let shape = shape_of(op);

        let mut line = format!("{pc:04}  {i:08x}  {:<14} ", op.to_string());
        render_operands(&mut line, shape, i, code, pc, module, &labels);
        let _ = writeln!(out, "{}", line.trim_end());

        pc += width(shape, i);
    }

    out
}

/// Pass 1: walk the code respecting instruction widths, collect every target pc,
/// and assign L-names in ascending pc order.
fn collect_labels(code: &[Instruction]) -> BTreeMap<usize, String> {
    let mut targets: BTreeMap<usize, ()> = BTreeMap::new();
    let mut pc = 0usize;

    while pc < code.len() {
        let i = code[pc];
        let shape = shape_of(inst::op(i));
        match shape {
            Shape::AxTarget => {
                targets.insert(inst::ax(i) as usize, ());
            }
            Shape::ACondTarget => {
                targets.insert(inst::bx(i) as usize, ());
            }
            Shape::CmpBranch => {
                // target is the following word (absolute pc)
                if let Some(t) = code.get(pc + 1) {
                    targets.insert(*t as usize, ());
                }
            }
            Shape::JTable => {
                // default + one word per case, all absolute pcs
                let end = (pc + width(shape, i)).min(code.len());
                for t in &code[(pc + 1).min(end)..end] {
                    targets.insert(*t as usize, ());
                }
            }
            _ => {}
        }
        pc += width(shape, i);
    }

    // assign names in pc order (BTreeMap iterates sorted)
    targets
        .into_keys()
        .enumerate()
        .map(|(n, target_pc)| (target_pc, format!("L{n}")))
        .collect()
}

/// Reassemble the 64-bit constant stored in the two words following `pc`.
/// Missing words (truncated stream) read as zero.
fn inline_const(code: &[Instruction], pc: usize) -> word {
    let lo = code.get(pc + 1).copied().unwrap_or(0) as word;
    let hi = code.get(pc + 2).copied().unwrap_or(0) as word;
    (hi << 32) | lo
}

fn render_operands(
    line: &mut String,
    shape: Shape,
    i: Instruction,
    code: &[Instruction],
    pc: usize,
    program: &Module,
    labels: &BTreeMap<usize, String>,
) {
    let a = inst::a(i);
    let b = inst::b(i);
    let c = inst::c(i);

    let label_for = |target: usize| -> String {
        match labels.get(&target) {
            Some(name) => name.clone(),
            None => format!("{target}"),
        }
    };

    match shape {
        Shape::None => {}
        Shape::A => {
            let _ = write!(line, "R{a}");
        }
        Shape::AB => {
            let _ = write!(line, "R{a}, R{b}");
        }
        Shape::Abc => {
            let _ = write!(line, "R{a}, R{b}, R{c}");
        }
        Shape::Abi => {
            let _ = write!(line, "R{a}, R{b}, ${}", inst::imm8(i));
        }
        Shape::AbcWord => {
            let thrown = code.get(pc + 1).copied().unwrap_or(0);
            let _ = write!(line, "R{a}, R{b}, R{c} ; throws {thrown}");
        }
        Shape::ABK => {
            let _ = write!(line, "R{a}, R{b}, {}", fmt_word(inline_const(code, pc)));
        }
        Shape::AK => {
            let _ = write!(line, "R{a}, {}", fmt_word(inline_const(code, pc)));
        }
        Shape::AData => {
            let offset = code.get(pc + 1).copied().unwrap_or(0);
            let _ = write!(line, "R{a}, data+{offset}");
        }
        Shape::AImmBx => {
            let _ = write!(line, "R{a}, ${}", inst::bx_imm(i));
        }
        Shape::Load => {
            let _ = write!(line, "R{a}, [R{b} + {c}]");
        }
        Shape::Store => {
            let _ = write!(line, "[R{b} + {c}], R{a}");
        }
        Shape::ACondTarget => {
            let _ = write!(line, "R{a}, @{}", label_for(inst::bx(i) as usize));
        }
        Shape::AxTarget => {
            let _ = write!(line, "@{}", label_for(inst::ax(i) as usize));
        }
        Shape::JTable => {
            let count = inst::bx(i) as usize;
            let default = code.get(pc + 1).copied().unwrap_or(0) as usize;
            let _ = write!(line, "R{a}, default @{}, [", label_for(default));
            for k in 0..count {
                let target = code.get(pc + 2 + k).copied().unwrap_or(0) as usize;
                if k > 0 {
                    line.push_str(", ");
                }
                let _ = write!(line, "@{}", label_for(target));
            }
            line.push(']');
        }
        Shape::ACall => {
            let fid = inst::bx(i) as usize;
            let _ = write!(line, "R{a}, #{fid} {}", fn_comment(program, fid));
        }
        Shape::ACallR => {
            let _ = write!(line, "R{a}, R{b}");
        }
        Shape::CmpBranch => {
            let target = code.get(pc + 1).copied().unwrap_or(0) as usize;
            let _ = write!(line, "R{b}, R{c}, @{}", label_for(target));
        }
        Shape::Syscall => {
            let index = code.get(pc + 1).copied().unwrap_or(0) as usize;
            let name = program.syscalls().get(index).map_or("<oob>", |call| call.name);
            let _ = write!(line, "R{a}, narg={b}, nret={c}, !{index} ; {name}");
        }
    }
}

fn fn_comment(program: &Module, id: usize) -> String {
    match program.functions().get(id) {
        Some(f) => format!("; {}", fmt_fn(program, f)),
        None => "; <oob>".into(),
    }
}

fn fmt_fn(module: &Module, f: &Function) -> String {
    match f.ty {
        FnType::Hxvm { entry_pc } => {
            format!("vm@{entry_pc} (narg={}, nret={}, nreg={})", f.narg, f.nret, f.nreg)
        }
        FnType::Native { ptr: fn_ptr } => {
            format!("native: {fn_ptr:?}")
        }
        FnType::Extern { import } => match module.imports().get(import as usize) {
            Some(imp) => format!("extern {}::{} (@{import})", imp.module, imp.name),
            None => format!("extern @{import} <oob>"),
        },
    }
}

/// A word is an opaque u64, since inline constants carry no type tags: it
/// is shown in hex and as an integer, and as a float when its bits are a
/// normal one.
fn fmt_word(w: word) -> String {
    let as_f = f64::from_bits(w);
    // Small integers read as subnormal floats; a float is shown only when
    // the bits plausibly hold one.
    match as_f.is_normal() {
        true => format!("0x{w:016x} (i={} f={as_f})", w as i64),
        false => format!("0x{w:016x} (i={})", w as i64),
    }
}
