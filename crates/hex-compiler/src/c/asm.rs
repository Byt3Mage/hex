//! Assembly blocks and naked functions (spec 14.8), as the `__asm__` of gcc and clang.
//!
//! A block is written with the registers it is written with in the source, so this chooses
//! those that the source leaves open, and C is told each by its name. Every bound register
//! is read and written, since the block may change it.
//!
//! The lines of a block are on the lines that they have in the source, for what the
//! assembler says of one.

use std::{collections::BTreeSet, fmt::Write};

use hex_syntax::span::Span;

use super::{Failed, FaultKind, Writer, body::Here, quoted};
use crate::{
    asm::{
        Bank, Reg, moves_stack,
        text::{Chosen, Filled, Piece, Value},
    },
    eval::info::{Form, Info},
    mir::{
        Asm, AsmBind, AsmGiven, Const, ConstKind,
        instance::{self, Code, Target},
    },
    resolve::DefId,
    source::FileId,
    target::Arch,
    types::ty::TyKind,
};

/// How a value is kept in a variable of C that is a register.
struct Kept {
    ty: &'static str,
    /// The variable is of a float, and the value of a number or a pointer, or the other way
    /// around.
    by_bits: bool,
}

/// An entry of the list that has a value.
struct Entry {
    number: u32,
    kept: Kept,
    info: std::rc::Rc<Info>,
    reads: bool,
}

/// The type of C for the register that has a value of the type `info`.
fn kept(info: &Info, bank: Bank) -> Kept {
    let is_float = matches!(info.form, Form::Float);
    let is_large = info.size > 4;
    let ty = match (bank, &info.form) {
        (Bank::Vector, _) => {
            if is_large {
                "f64"
            } else {
                "f32"
            }
        }
        (_, Form::Thin(_) | Form::Fn) => "P",
        (_, Form::Int { signed: true, .. }) => {
            if is_large {
                "i64"
            } else {
                "i32"
            }
        }
        _ => {
            if is_large {
                "u64"
            } else {
                "u32"
            }
        }
    };
    Kept { ty, by_bits: is_float != (bank == Bank::Vector) }
}

impl Writer<'_> {
    /// The block `asm`, which is at `span`.
    pub(super) fn asm(&mut self, here: &Here, out: &mut String, asm: &Asm, span: Span) -> Result<(), Failed> {
        self.for_this_target(here, asm, span)?;
        let block = &asm.block;
        let regs = self.registers(here, asm)?;
        let mut entries = Vec::with_capacity(asm.binds.len());
        out.push_str("    {\n");
        for &(number, bind) in &asm.binds {
            let bank = regs[number as usize].bank;
            let (value, info, reads) = match bind {
                AsmBind::In(value) => {
                    let (value, info) = self.operand(here, value)?;
                    (value, info, true)
                }
                AsmBind::Out { place, reads } => {
                    let info = here.info(place).clone();
                    let value = if reads && (info.size > 0) { self.read(here, place)? } else { String::new() };
                    (value, info, reads)
                }
            };
            // One of no size has nothing in the register.
            let reads = reads && (info.size > 0);
            let own = Entry { number, kept: kept(&info, bank), info, reads };
            if own.reads {
                let Kept { ty, by_bits } = own.kept;
                let value = match by_bits {
                    true => format!("BITS({ty}, ({}){value})", bits_of(ty)),
                    false => format!("({ty}){value}"),
                };
                let _ = writeln!(out, "    {ty} v{number} = {value};");
            }
            entries.push(own);
        }
        // Nothing comes between these and the block, which might use the registers.
        for own in &entries {
            let name = &block.isa.in_c(regs[own.number as usize])[0];
            let start = if own.reads { format!(" = v{}", own.number) } else { String::new() };
            let _ = writeln!(
                out,
                "    register {} r{} __asm__(\"{name}\"){start};",
                own.kept.ty, own.number
            );
        }
        let text = self.text_of(here, asm, &regs, true)?;
        let _ = write!(out, "{text}\n    :");
        for (index, own) in entries.iter().enumerate() {
            let how = match (regs[own.number as usize], block.isa.arch()) {
                (Reg { bank: Bank::General, .. }, _) => "r",
                (_, Arch::X86_64) => "x",
                (_, Arch::Aarch64) => "w",
                (Reg { count: 1, .. }, Arch::Arm) => "t",
                (_, Arch::Arm) => "w",
                (_, Arch::Riscv32 | Arch::Riscv64) => "f",
            };
            let comma = if index == 0 { "" } else { "," };
            let way = if own.reads { "+" } else { "=" };
            let _ = write!(out, "{comma} \"{way}{how}\"(r{})", own.number);
        }
        let mut changed: BTreeSet<String> = BTreeSet::new();
        let has_value = |reg: Reg| entries.iter().any(|own| regs[own.number as usize].overlaps(reg));
        for &reg in block.named.iter().chain(&regs) {
            if (reg.bank != Bank::Other) && block.isa.kept(reg).is_none() && !has_value(reg) {
                changed.extend(block.isa.in_c(reg));
            }
        }
        out.push_str(" : : \"memory\", \"cc\"");
        for name in &changed {
            let _ = write!(out, ", \"{name}\"");
        }
        out.push_str(");\n#line 1 \"generated\"\n");
        for (own, &(_, bind)) in entries.iter().zip(&asm.binds) {
            let AsmBind::Out { place, .. } = bind else { continue };
            if own.info.size == 0 {
                continue;
            }
            let ty = self.ty(own.info.ty)?;
            let Kept { ty: kept, by_bits } = own.kept;
            let value = match by_bits {
                true => format!("({ty})BITS({}, r{})", bits_of(kept), own.number),
                false => format!("({ty})r{}", own.number),
            };
            self.store(here, out, place, &value)?;
        }
        out.push_str("    }\n");
        Ok(())
    }

    /// What is between the braces of a naked function.
    pub(super) fn naked(&mut self, here: &Here, asm: &Asm, span: Span) -> Result<String, Failed> {
        self.for_this_target(here, asm, span)?;
        let text = self.text_of(here, asm, &[], false)?;
        let mut out = String::new();
        if block_is_for(asm, Arch::Aarch64) {
            out.push_str(
                "#if !defined(__clang__)\n#error \"gcc has no naked functions for aarch64, and clang does\"\n#endif\n",
            );
        }
        let _ = write!(out, "{text});\n#line 1 \"generated\"\n");
        Ok(out)
    }

    fn for_this_target(&mut self, here: &Here, asm: &Asm, span: Span) -> Result<(), Failed> {
        let own = self.db.target.arch;
        if block_is_for(asm, own) {
            return Ok(());
        }
        let what = format!(
            "an assembly block for `{}` is reached in a program for `{}`; \
             choose one with `comptime if` on `core::target::ARCH`",
            asm.block.isa.name(),
            own.name()
        );
        let within = self.within_at(here.file, Some(span));
        Err(self.fault(FaultKind::Wrong, what, within))
    }

    // ---------------------------------------------------------------------
    // Registers

    /// The register of each entry of the list, with one chosen where the source leaves that
    /// open.
    fn registers(&mut self, here: &Here, asm: &Asm) -> Result<Vec<Reg>, Failed> {
        let block = &asm.block;
        let mut taken: Vec<Reg> = block.named.clone();
        taken.extend(block.binds.iter().filter_map(|bind| bind.reg));
        let mut regs = Vec::with_capacity(block.binds.len());
        for (index, bind) in block.binds.iter().enumerate() {
            if let Some(reg) = bind.reg {
                regs.push(reg);
                continue;
            }
            let bound = asm.binds.iter().find(|(entry, _)| *entry == index as u32);
            let (is_float, size) = match bound {
                Some(&(_, bind)) => {
                    let info = self.bound_info(here, bind)?;
                    (matches!(info.form, Form::Float), info.size)
                }
                None => (false, block.isa.word()),
            };
            let bank = if is_float { Bank::Vector } else { Bank::General };
            // A large float is in two units of `arm`.
            let is_two = is_float && (size > 4) && (block.isa.arch() == Arch::Arm);
            let count = if is_two { 2 } else { 1 };
            let all = block.isa.free(bank).iter();
            let mut free = all.map(|&first| Reg { bank, first, count, bytes: size as u8 });
            let Some(reg) = free.find(|reg| !taken.iter().any(|own| own.overlaps(*reg))) else {
                let what = format!("this block needs more registers than `{}` has", block.isa.name());
                let within = self.within.clone();
                return Err(self.fault(FaultKind::Wrong, what, within));
            };
            taken.push(reg);
            regs.push(reg);
        }
        Ok(regs)
    }

    fn bound_info(&mut self, here: &Here, bind: AsmBind) -> Result<std::rc::Rc<Info>, Failed> {
        match bind {
            AsmBind::In(value) => Ok(self.operand(here, value)?.1),
            AsmBind::Out { place, .. } => Ok(here.info(place).clone()),
        }
    }

    // ---------------------------------------------------------------------
    // The text

    /// The `__asm__` up to the end of its text. `is_inline` when C fills something into it,
    /// so that some of its characters are written in another way.
    fn text_of(&mut self, here: &Here, asm: &Asm, regs: &[Reg], is_inline: bool) -> Result<String, Failed> {
        let block = &asm.block;
        let is_x86 = block.isa.arch() == Arch::X86_64;
        let mut values = Vec::with_capacity(asm.values.len());
        for &value in &asm.values {
            values.push(match value {
                AsmGiven::Static(def) => Value::Symbol(self.static_symbol(def)?),
                AsmGiven::Const(slot) => self.asm_value(here, here.instance.tables[slot])?,
            });
        }
        let mut widths = Vec::with_capacity(asm.widths.len());
        for &width in &asm.widths {
            widths.push(self.info(here.instance.tables[width])?.size);
        }
        let mut chosen = Vec::with_capacity(regs.len());
        for reg in regs {
            chosen.push(Chosen {
                name: block.isa.view(*reg, reg.bytes.into()),
                whole: block.isa.view(*reg, 16),
            });
        }
        let filled = Filled { chosen: &chosen, values: &values, widths: &widths };
        let lines = block.text(&filled);

        // The functions of C keep something below the stack pointer when they call nothing.
        let moves = is_inline && is_x86 && moves_stack(block);
        let mut first = String::new();
        if is_x86 {
            first.push_str(".intel_syntax noprefix; ");
        }
        if moves {
            first.push_str("lea rsp, [rsp - 128]; ");
        }
        let mut last = String::new();
        if moves {
            last.push_str("lea rsp, [rsp + 128]; ");
        }
        if is_x86 {
            last.push_str(".att_syntax prefix");
        }
        let start = lines_start(self, here.file, block.lines.first().map(|line| line.at));
        let how = if is_inline { "__asm__ volatile(" } else { "__asm__(" };
        let mut out = match &start {
            Some((path, line)) => format!("#line {line} {}\n    {how}", quoted(path.as_bytes())),
            None => format!("    {how}"),
        };
        let escape = |text: &str| match is_inline {
            true => escaped(text, is_x86),
            false => text.to_string(),
        };
        out.push_str(&quoted(escape(&first).as_bytes()));
        let mut now = start.as_ref().map_or(0, |(_, line)| *line);
        for (line, pieces) in block.lines.iter().zip(&lines) {
            // What a macro of another file gave stays on the line before it.
            if let Some((path, at)) = lines_start(self, here.file, Some(line.at))
                && start.as_ref().is_some_and(|(first, _)| *first == path)
            {
                while now < at {
                    out.push_str(" \"\\n\"\n");
                    now += 1;
                }
            }
            for piece in pieces {
                match piece {
                    Piece::Text(text) => _ = write!(out, " {}", quoted(escape(text).as_bytes())),
                    Piece::Symbol(name) => {
                        let _ = write!(out, " TEXT(__USER_LABEL_PREFIX__) {}", quoted(name.as_bytes()));
                    }
                }
            }
            out.push_str(" \"; \"");
        }
        let _ = write!(out, " \"\\n\"\n    {}", quoted(escape(&last).as_bytes()));
        Ok(out)
    }

    fn asm_value(&mut self, here: &Here, own: Const) -> Result<Value, Failed> {
        let code = match own.kind {
            ConstKind::Int(value) => return Ok(Value::Number(value)),
            ConstKind::Fn(of) => {
                let name = match instance::resolve(self.db, of) {
                    Target::Code(code) => {
                        let name = self.value_of_code(code)?;
                        self.kept.insert(format!("(P){name}"));
                        self.symbol(of.def).unwrap_or(name.to_string())
                    }
                    Target::Foreign(def) => {
                        self.foreign(def)?;
                        self.db.name_of(def)
                    }
                    _ => return Err(self.failed(format!("the symbol of `{}`", self.db.path(of.def)))),
                };
                return Ok(Value::Symbol(name));
            }
            ConstKind::Item { of, .. } => match instance::resolve(self.db, of) {
                Target::Code(code) => Some(code),
                _ => None,
            },
            ConstKind::Computed { index, .. } => {
                let of = self.db.function_of(here.instance.code);
                of.map(|of| Code::Computed { of, index })
            }
            _ => None,
        };
        let size = self.info(own.ty)?.size as usize;
        let data = code.and_then(|code| self.db.value_of(code));
        let Some(bits) = data.and_then(|id| self.db.data(id).number(0, size)) else {
            return Err(self.failed("a number in an assembly block".to_string()));
        };
        let is_signed = matches!(
            self.db.types.kind(own.ty),
            TyKind::Int { signed: true, .. } | TyKind::Size { signed: true }
        );
        let up = 64 - ((size as u32) * 8).clamp(1, 64);
        Ok(Value::Number(match is_signed {
            true => i128::from(((bits << up) as i64) >> up),
            false => i128::from(bits),
        }))
    }

    /// The symbol of a static, which C then keeps.
    fn static_symbol(&mut self, def: DefId) -> Result<String, Failed> {
        let name = self.static_data(def)?;
        self.kept.insert(format!("(P)&{name}"));
        Ok(match self.symbol(def) {
            Some(symbol) => symbol,
            None => name.to_string(),
        })
    }
}

fn block_is_for(asm: &Asm, arch: Arch) -> bool {
    asm.block.isa.arch() == arch
}

/// The type of C with the bits of a `ty`.
fn bits_of(ty: &str) -> &'static str {
    match ty {
        "f32" => "u32",
        "f64" => "u64",
        "i32" | "u32" => "f32",
        _ => "f64",
    }
}

/// The file and the line where `at` is shown.
fn lines_start(writer: &mut Writer, file: Option<FileId>, at: Option<Span>) -> Option<(String, u32)> {
    let (file, span) = writer.db.shown_at(file?, at?);
    let source = writer.db.sources.get(file);
    Some((source.path.display().to_string(), source.line(span.start) as u32))
}

/// `text` in an `__asm__` with operands, where `%` starts one. On x86, braces have a choice
/// between two ways to write it.
fn escaped(text: &str, is_x86: bool) -> String {
    let mut out = String::with_capacity(text.len());
    for letter in text.chars() {
        if (letter == '%') || (is_x86 && matches!(letter, '{' | '|' | '}')) {
            out.push('%');
        }
        out.push(letter);
    }
    out
}
