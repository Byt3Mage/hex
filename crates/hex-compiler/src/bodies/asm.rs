//! Assembly blocks: the values that a block has in registers, and what each name in its
//! instructions is (spec 14.8.3 to 14.8.8). What an instruction does is for the assembler.
//!
//! All of this is checked whatever the program is compiled for, so that a block for another
//! instruction set has its mistakes told too.

use hex_syntax::{
    ast::{
        AsmBlock, AsmItem, AsmMask, AsmMem, AsmOperand, AsmValue, BinOp, ExprId, ExprKind, FieldName, Ident, Lit, UnOp,
    },
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    BodyErrorKind, Checker, Want,
    tree::{AsmGiven, FnRef, Kind, Node, Stands},
};
use crate::{
    asm::{self, Bank, Bind, Block, Inst, Isa, Kept, Line, LineKind, Mem, Operand, Part, Reg, Term},
    resolve::{DefId, DefKind, Res},
    types::{
        items::ParamKind,
        ty::{Arg, TyId, TyKind, VarClass},
    },
};

/// A value or a place that a block has in a register.
pub struct Bound {
    pub node: Node,
    pub isa: &'static dyn Isa,
    /// `None` when the compiler chooses it.
    pub reg: Option<Reg>,
}

/// A block while it is read.
struct Reading {
    isa: &'static dyn Isa,
    is_naked: bool,
    /// The names of the registers that the compiler chooses, with their entries.
    chosen: Vec<(Symbol, u32)>,
    labels: Vec<Symbol>,
    values: Vec<AsmGiven>,
    widths: Vec<TyId>,
    named: Vec<Reg>,
}

impl Kept {
    fn why(self) -> &'static str {
        match self {
            Kept::Stack => "it is the stack pointer, which a block leaves as it was",
            Kept::Frame => "the compiler reaches the locals of a function through it",
            Kept::Counter => "it says where the program is",
            Kept::Zero => "it is always 0",
            Kept::Platform => "the platform keeps it for itself",
        }
    }
}

impl Checker<'_> {
    /// The block of a function, or with `is_naked`, the one that is all of it.
    pub fn asm(&mut self, block: &AsmBlock, is_naked: bool) -> Node {
        if !self.in_unsafe && !is_naked {
            let what = "an assembly block";
            self.error(block.isa.span, BodyErrorKind::NeedsUnsafe { what });
        }
        // One that is not known was reported.
        let isa = asm::isa(self.db.text(block.isa.name));
        let (entries, binds) = self.asm_binds(block, isa);
        let void = self.void();
        let ty = if is_naked { self.never() } else { void };
        let Some(isa) = isa else {
            return self.node(Kind::Void, void, block.span);
        };
        let parsed = self.parsed.clone();
        let mut own = Reading {
            isa,
            is_naked,
            chosen: Vec::new(),
            labels: self.asm_labels(block, isa),
            values: Vec::new(),
            widths: Vec::new(),
            named: Vec::new(),
        };
        for (index, (bind, entry)) in parsed.ast.list(block.binds).iter().zip(&entries).enumerate() {
            if entry.reg.is_none() {
                own.chosen.push((bind.reg.name, index as u32));
            }
        }
        let mut lines = Vec::with_capacity(block.items.len());
        let mut labels = 0;
        for item in parsed.ast.list(block.items) {
            match *item {
                AsmItem::Label(name) => {
                    lines.push(Line { at: name.span, kind: LineKind::Label(labels) });
                    labels += 1;
                }
                AsmItem::Inst { prefixes, mnemonic, operands, span } => {
                    let words = |names: List<Ident>| parsed.ast.list(names).iter().map(|name| name.name);
                    let prefixes = words(prefixes).map(|name| self.db.text(name).to_string()).collect();
                    let mnemonic = self.db.text(mnemonic.name).to_string();
                    let mut inst = Inst {
                        prefixes,
                        mnemonic,
                        operands: Vec::with_capacity(operands.len()),
                    };
                    for operand in parsed.ast.list(operands) {
                        let Some(operand) = self.asm_operand(&mut own, &inst, operand) else { continue };
                        inst.operands.push(operand);
                    }
                    lines.push(Line { at: span, kind: LineKind::Inst(inst) });
                }
            }
        }
        let ends = matches!(lines.last(), Some(Line { kind: LineKind::Inst(inst), .. }) if isa.leaves(inst));
        if is_naked && !ends {
            let at = lines.last().map_or(block.span, |line| line.at);
            self.error(at, BodyErrorKind::NakedEnd);
        }
        if !is_naked {
            self.hidden_changes(&own, &entries, &binds, &lines);
        }
        let Reading { values, widths, named, .. } = own;
        let read = Block { isa, binds: entries, lines, named };
        self.node(Kind::Asm { block: read.into(), binds, values, widths }, ty, block.span)
    }

    // ---------------------------------------------------------------------
    // The list before a block

    /// What the list says of each register, and the value or the place that each entry with
    /// one has, by the index of the entry.
    fn asm_binds(&mut self, block: &AsmBlock, isa: Option<&'static dyn Isa>) -> (Vec<Bind>, Vec<(u32, Node)>) {
        let parsed = self.parsed.clone();
        let list = parsed.ast.list(block.binds);
        let mut entries: Vec<Bind> = Vec::with_capacity(list.len());
        let mut nodes = Vec::with_capacity(list.len());
        for (index, bind) in list.iter().enumerate() {
            let name = self.db.text(bind.reg.name).to_string();
            let reg = isa.and_then(|isa| isa.register(&name));
            if let Some(isa) = isa {
                self.asm_bindable(isa, reg, &name, bind.reg.span);
            }
            let earlier = entries.iter().zip(list).find(|(own, other)| match (own.reg, reg) {
                (Some(own), Some(reg)) => own.overlaps(reg),
                (None, None) => other.reg.name == bind.reg.name,
                _ => false,
            });
            if let Some((_, other)) = earlier {
                let other = self.db.text(other.reg.name).to_string();
                self.error(bind.reg.span, BodyErrorKind::BoundTwice { name, other });
            }
            entries.push(Bind {
                reg,
                is_out: matches!(bind.value, AsmValue::Out(_)),
            });
            let node = match bind.value {
                AsmValue::In(value) => self.expr(value, Want::Nothing),
                AsmValue::Out(place) => {
                    let at = self.span(place);
                    let place = self.expr(place, Want::Nothing);
                    if !self.body.is_place(place) && !self.is_error(self.body[place].ty) {
                        let kind = self.not_assigned(place, at);
                        self.error(at, kind);
                    }
                    self.make_mutable(place, at);
                    self.after.changed.push((place, true));
                    place
                }
                AsmValue::Changed => continue,
            };
            if let Some(isa) = isa {
                self.after.registers.push(Bound { node, isa, reg });
            }
            nodes.push((index as u32, node));
        }
        (entries, nodes)
    }

    fn asm_bindable(&mut self, isa: &dyn Isa, reg: Option<Reg>, name: &str, at: Span) {
        let Some(reg) = reg else { return };
        let is_high = (reg.bank == Bank::General) && (reg.bytes == 1) && (isa.view(reg, 1) != name);
        let why = match isa.kept(reg) {
            Some(kept) => kept.why().to_string(),
            None if is_high => format!("a value is in the low part of a register; bind `{}`", isa.view(reg, 8)),
            None if (reg.bank == Bank::Other) || (reg.count > 2) || isa.in_c(reg).is_empty() => {
                "only general registers and those of single floats hold a value of Hexlang".to_string()
            }
            None => return,
        };
        self.error(at, BodyErrorKind::NotBound { name: name.to_string(), why });
    }

    // ---------------------------------------------------------------------
    // Instructions

    /// The labels of a block, in order.
    fn asm_labels(&mut self, block: &AsmBlock, isa: &dyn Isa) -> Vec<Symbol> {
        let parsed = self.parsed.clone();
        let mut labels = Vec::new();
        for item in parsed.ast.list(block.items) {
            let AsmItem::Label(label) = *item else { continue };
            let name = self.db.text(label.name).to_string();
            let is_chosen = parsed
                .ast
                .list(block.binds)
                .iter()
                .any(|bind| bind.reg.name == label.name);
            if (isa.register(&name).is_some()) || is_chosen {
                self.error(label.span, BodyErrorKind::LabelIsRegister { name });
            } else if labels.contains(&label.name) {
                self.error(label.span, BodyErrorKind::LabelTwice { name });
            }
            labels.push(label.name);
        }
        labels
    }

    /// `None` for one with an error, which is reported.
    fn asm_operand(&mut self, own: &mut Reading, inst: &Inst, operand: &AsmOperand) -> Option<Operand> {
        let parsed = self.parsed.clone();
        Some(match *operand {
            AsmOperand::Expr(expr) => {
                let part = self.asm_part(own, expr)?;
                if matches!(part, Part::Symbol(_) | Part::Label(_)) && !own.isa.takes_name(inst) {
                    let name = self.source(self.span(expr));
                    return self.asm_error(expr, BodyErrorKind::BareSymbol { name });
                }
                Operand::Part(part)
            }
            AsmOperand::Writeback(reg) => Operand::Writeback(self.asm_register(own, reg)?),
            AsmOperand::Modified { name, amount } => Operand::Modified {
                name: self.db.text(name.name).to_string(),
                amount: self.asm_part(own, amount)?,
            },
            AsmOperand::Masked { reg, mask } => {
                let mask = self.asm_mask(mask);
                Operand::Masked { reg: self.asm_register(own, reg)?, mask }
            }
            AsmOperand::Rounding(how) => Operand::Rounding(self.db.text(how.name).to_string()),
            AsmOperand::RegList { regs, lane, caret } => {
                let mut list = Vec::with_capacity(regs.len());
                for &reg in parsed.ast.list(regs) {
                    list.push(match parsed.ast[reg].kind {
                        ExprKind::Binary { op: BinOp::Sub, lhs, rhs } => {
                            let from = self.asm_register(own, lhs)?;
                            let to = self.asm_register(own, rhs)?;
                            self.asm_between(own, &from, &to);
                            (from, Some(to))
                        }
                        _ => (self.asm_register(own, reg)?, None),
                    });
                }
                let lane = match lane {
                    Some(lane) => Some(self.asm_value(own, lane)?),
                    None => None,
                };
                Operand::List { regs: list, lane, caret }
            }
            AsmOperand::Mem(AsmMem {
                segment,
                address,
                writeback,
                mask,
                broadcast,
                width,
            }) => {
                let mut terms = Vec::new();
                self.asm_terms(own, address, false, &mut terms)?;
                if !own.isa.has_address(&terms) {
                    let isa = own.isa.name();
                    return self.asm_error(address, BodyErrorKind::NoSuchAddress { isa });
                }
                let width = match width {
                    Some(width) if !own.isa.has_width() => {
                        let isa = own.isa.name();
                        return self.asm_error(width, BodyErrorKind::NoWidth { isa });
                    }
                    Some(width) => {
                        let ty = self.written_ty(width).0;
                        if self.is_error(ty) {
                            return None;
                        }
                        own.widths.push(ty);
                        Some(own.widths.len() as u32 - 1)
                    }
                    None => None,
                };
                let text = |this: &Self, name: Ident| this.db.text(name.name).to_string();
                Operand::Mem(Mem {
                    segment: segment.map(|name| text(self, name)),
                    terms,
                    writeback,
                    mask: mask.map(|mask| self.asm_mask(mask)),
                    broadcast: broadcast.map(|name| text(self, name)),
                    width,
                })
            }
        })
    }

    fn asm_mask(&self, mask: AsmMask) -> String {
        let zero = if mask.zeroing { "{z}" } else { "" };
        format!("{{{}}}{zero}", self.db.text(mask.reg.name))
    }

    /// Those between the first and the last of `{r4 - r7}` are named too.
    fn asm_between(&mut self, own: &mut Reading, from: &Part, to: &Part) {
        let bare = |part: &Part| match part {
            Part::Arranged { reg, .. } => match **reg {
                Part::Reg(reg, _) => Some(reg),
                _ => None,
            },
            Part::Reg(reg, _) => Some(*reg),
            _ => None,
        };
        if let (Some(from), Some(to)) = (bare(from), bare(to))
            && (from.bank == to.bank)
        {
            for first in (from.first..=to.first).step_by(from.count.into()) {
                own.name(Reg { first, ..from });
            }
        }
    }

    /// What is added up in the address `expr`.
    fn asm_terms(&mut self, own: &mut Reading, expr: ExprId, is_minus: bool, terms: &mut Vec<Term>) -> Option<()> {
        let parsed = self.parsed.clone();
        match parsed.ast[expr].kind {
            ExprKind::Paren(inner) => return self.asm_terms(own, inner, is_minus, terms),
            ExprKind::Binary { op: op @ (BinOp::Add | BinOp::Sub), lhs, rhs } if self.names_a_part(own, expr) => {
                self.asm_terms(own, lhs, is_minus, terms)?;
                return self.asm_terms(own, rhs, is_minus != (op == BinOp::Sub), terms);
            }
            ExprKind::Binary { op: BinOp::Mul, lhs, rhs } if self.names_a_part(own, expr) => {
                let (reg, scale) = if self.names_a_part(own, lhs) { (lhs, rhs) } else { (rhs, lhs) };
                let part = self.asm_register(own, reg)?;
                let scale = Some(self.asm_value(own, scale)?);
                terms.push(Term { is_minus, part, scale });
            }
            _ => {
                let part = self.asm_part(own, expr)?;
                terms.push(Term { is_minus, part, scale: None });
            }
        }
        Some(())
    }

    /// Whether `expr` has a register, a label, or a symbol in it that its address is made of.
    fn names_a_part(&mut self, own: &Reading, expr: ExprId) -> bool {
        let parsed = self.parsed.clone();
        match parsed.ast[expr].kind {
            ExprKind::Paren(inner) => self.names_a_part(own, inner),
            ExprKind::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul, lhs, rhs } => {
                self.names_a_part(own, lhs) || self.names_a_part(own, rhs)
            }
            ExprKind::Name(name) => {
                let is_own = own.chosen.iter().any(|&(own, _)| own == name.name) || own.labels.contains(&name.name);
                is_own || own.isa.register(self.db.text(name.name)).is_some() || self.asm_symbol(expr).is_some()
            }
            ExprKind::Path { .. } => self.asm_symbol(expr).is_some(),
            _ => false,
        }
    }

    /// The function or the static that `expr` names.
    fn asm_symbol(&self, expr: ExprId) -> Option<DefId> {
        match self.res.names.get(&expr) {
            Some(&Res::Def(def)) => matches!(self.db.def(def).kind, DefKind::Fn | DefKind::Static).then_some(def),
            _ => None,
        }
    }

    fn asm_register(&mut self, own: &mut Reading, expr: ExprId) -> Option<Part> {
        let part = self.asm_part(own, expr)?;
        match part {
            Part::Reg(..) | Part::Chosen(_) | Part::Arranged { .. } => Some(part),
            _ => {
                let what = self.source(self.span(expr));
                self.asm_error(expr, BodyErrorKind::NeedsRegister { what })
            }
        }
    }

    fn asm_part(&mut self, own: &mut Reading, expr: ExprId) -> Option<Part> {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        match ast[expr].kind {
            ExprKind::Paren(inner) => self.asm_part(own, inner),
            ExprKind::Name(name) => self.asm_name(own, expr, name),
            ExprKind::Path { .. } if self.asm_symbol(expr).is_some() => self.asm_symbol_part(own, expr),
            ExprKind::Field { base, name } if self.names_a_part(own, base) => {
                let reg = self.asm_register(own, base)?.into();
                let how = match name {
                    FieldName::Named(name) => self.db.text(name.name).to_string(),
                    FieldName::Index { index, .. } => index.to_string(),
                };
                Some(Part::Arranged { reg, how, lane: None })
            }
            ExprKind::Index { base, index } if matches!(ast[base].kind, ExprKind::Field { .. }) => {
                match self.asm_part(own, base)? {
                    Part::Arranged { reg, how, lane: None } => {
                        let lane = Some(self.asm_value(own, index)?.into());
                        Some(Part::Arranged { reg, how, lane })
                    }
                    _ => self.asm_value(own, expr),
                }
            }
            // `st(1)`, a register of the old unit for floats
            ExprKind::Call { callee, args, .. } if matches!(ast[callee].kind, ExprKind::Name(name) if own.isa.register(self.db.text(name.name)).is_some()) =>
            {
                let [arg] = ast.list(args) else {
                    let what = self.source(self.span(expr));
                    return self.asm_error(expr, BodyErrorKind::NeedsRegister { what });
                };
                match self.asm_value(own, *arg)? {
                    Part::Number(number) => {
                        let name = self.source(self.span(callee));
                        Some(Part::Word(format!("{name}({number})")))
                    }
                    _ => {
                        let what = self.source(self.span(expr));
                        self.asm_error(expr, BodyErrorKind::NeedsRegister { what })
                    }
                }
            }
            _ => self.asm_value(own, expr),
        }
    }

    fn asm_name(&mut self, own: &mut Reading, expr: ExprId, name: Ident) -> Option<Part> {
        if let Some(&(_, entry)) = own.chosen.iter().find(|&&(own, _)| own == name.name) {
            return Some(Part::Chosen(entry));
        }
        let text = self.db.text(name.name).to_string();
        if let Some(reg) = own.isa.register(&text) {
            if !own.is_naked && (own.isa.kept(reg) == Some(Kept::Frame)) {
                return self.asm_error(expr, BodyErrorKind::FrameRegister { name: text });
            }
            own.name(reg);
            return Some(Part::Reg(reg, text));
        }
        if let Some(label) = own.labels.iter().position(|&own| own == name.name) {
            return Some(Part::Label(label as u32));
        }
        let is_word = own.isa.is_word(&text);
        match self.res.names.get(&expr) {
            Some(&Res::Def(_)) if self.asm_symbol(expr).is_some() && !is_word => self.asm_symbol_part(own, expr),
            Some(&Res::Def(_)) if self.asm_symbol(expr).is_some() => Some(Part::Word(text)),
            Some(&Res::Local(local)) if matches!(self.stands_for(local), Stands::Local(_)) => match is_word {
                true => Some(Part::Word(text)),
                false if own.is_naked => self.asm_error(expr, BodyErrorKind::ParamInNaked { name: text }),
                false => self.asm_error(expr, BodyErrorKind::LocalInAsm { name: text }),
            },
            Some(_) => self.asm_value(own, expr),
            None if is_word || own.isa.has_more_words() => Some(Part::Word(text)),
            None => {
                let isa = own.isa.name();
                self.asm_error(expr, BodyErrorKind::UnknownInAsm { name: text, isa })
            }
        }
    }

    fn asm_symbol_part(&mut self, own: &mut Reading, expr: ExprId) -> Option<Part> {
        let def = self.asm_symbol(expr)?;
        let name = self.db.name_of(def);
        if self.db.def(def).kind == DefKind::Static {
            if self.db.has_attr(def, "thread_local") {
                return self.asm_error(expr, BodyErrorKind::ThreadLocal { name });
            }
            own.values.push(AsmGiven::Static(def));
            return Some(Part::Symbol(own.values.len() as u32 - 1));
        }
        let shapes = self.db.param_shapes(def);
        let is_generic = shapes.iter().any(|shape| !matches!(shape, ParamKind::Origin { .. }));
        if is_generic || !self.db.member_args(def).is_empty() || self.is_builtin(def) || !self.has_code(def) {
            return self.asm_error(expr, BodyErrorKind::NoSymbol { name });
        }
        let erased = Arg::Origin(self.db.types.erased);
        let args = self.db.types.list_of(&vec![erased; shapes.len()]);
        let ty = self.intern(TyKind::FnDef { def, args });
        let node = self.node(Kind::Fn(FnRef { def, args }), ty, self.span(expr));
        own.values.push(AsmGiven::Node(node));
        Some(Part::Symbol(own.values.len() as u32 - 1))
    }

    /// Whether a linker can know the function `def`: it has a body, or is from an `extern`
    /// block.
    fn has_code(&mut self, def: DefId) -> bool {
        self.is_foreign(def) || self.db.has_default(def)
    }

    /// The number that `expr` is, which is known when the program is compiled.
    fn asm_value(&mut self, own: &mut Reading, expr: ExprId) -> Option<Part> {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let mut plain = expr;
        while let ExprKind::Paren(inner) = ast[plain].kind {
            plain = inner;
        }
        // One that is written may be of any size that the instruction has.
        match ast[plain].kind {
            ExprKind::Lit(Lit::Int(value)) => return Some(Part::Number(value.into())),
            ExprKind::Unary { op: UnOp::Neg, operand } => {
                if let ExprKind::Lit(Lit::Int(value)) = ast[operand].kind {
                    return Some(Part::Number(-i128::from(value)));
                }
            }
            _ => {}
        }
        if self.names_a_part(own, expr) {
            let what = self.source(self.span(expr));
            return self.asm_error(expr, BodyErrorKind::NotANumber { what });
        }
        let i64 = self.intern(TyKind::Int { signed: true, bits: 64 });
        let in_comptime = std::mem::replace(&mut self.in_comptime, true);
        let around = std::mem::take(&mut self.around);
        let mut node = self.expr(expr, Want::Hint(i64));
        if let TyKind::Var { class: VarClass::Int, .. } = self.kind_of(node) {
            node = self.coerce(node, i64);
        }
        self.around = around;
        self.in_comptime = in_comptime;
        let ty = self.body[node].ty;
        if self.is_error(ty) {
            return None;
        }
        self.after.immediates.push(node);
        let node = self.node(Kind::Comptime(node), ty, self.span(expr));
        own.values.push(AsmGiven::Node(node));
        Some(Part::Value(own.values.len() as u32 - 1))
    }

    fn asm_error<T>(&mut self, at: ExprId, kind: BodyErrorKind) -> Option<T> {
        self.error(self.span(at), kind);
        None
    }

    // ---------------------------------------------------------------------
    // What an instruction changes and does not name

    fn hidden_changes(&mut self, own: &Reading, entries: &[Bind], binds: &[(u32, Node)], lines: &[Line]) {
        for line in lines {
            let LineKind::Inst(inst) = &line.kind else { continue };
            let hidden = own.isa.hidden(inst, &mut |operand| self.asm_bytes(own, binds, operand));
            let missing = |name: &&&str| {
                let reg = own.isa.register(name).expect("the instruction set has it");
                let is_named = own.named.iter().any(|own| own.overlaps(reg));
                let is_bound = entries
                    .iter()
                    .any(|entry| entry.reg.is_some_and(|own| own.overlaps(reg)));
                !is_named && !is_bound
            };
            let missing: Vec<&str> = hidden.iter().filter(missing).copied().collect();
            if missing.is_empty() {
                continue;
            }
            let changed: Vec<String> = missing.iter().map(|name| format!("`{name}`")).collect();
            let changed = match &changed[..] {
                [others @ .., last] if others.len() > 1 => format!("{}, and {last}", others.join(", ")),
                _ => changed.join(" and "),
            };
            let add: Vec<String> = missing.iter().map(|name| format!("{name}: _")).collect();
            let kind = BodyErrorKind::HiddenChange {
                inst: inst.mnemonic.clone(),
                changed,
                add: add.join(", "),
            };
            self.error(line.at, kind);
        }
    }

    /// The size of `operand`, when it is known here.
    fn asm_bytes(&mut self, own: &Reading, binds: &[(u32, Node)], operand: &Operand) -> Option<u64> {
        let ty = match operand {
            Operand::Part(Part::Reg(reg, _)) => return Some(reg.bytes.into()),
            Operand::Part(Part::Chosen(entry)) => {
                let bound = binds.iter().find(|(own, _)| own == entry);
                self.body[bound?.1].ty
            }
            Operand::Mem(Mem { width: Some(width), .. }) => own.widths[*width as usize],
            _ => return None,
        };
        let ty = self.known_ty(ty)?;
        self.db.layout(ty).ok().map(|layout| layout.size)
    }

    /// `ty`, when nothing in it is still to be found out or depends on a parameter.
    fn known_ty(&mut self, ty: TyId) -> Option<TyId> {
        let ty = self.resolve(ty);
        let is_open = self.db.types.has_vars(Arg::Ty(ty)) || self.db.types.has_params(Arg::Ty(ty));
        (!is_open).then_some(ty)
    }
}

impl Reading {
    fn name(&mut self, reg: Reg) {
        if !self.named.contains(&reg) {
            self.named.push(reg);
        }
    }
}
