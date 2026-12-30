//! Writes an assembly block as the assembler reads it.

use super::{Block, Inst, Isa, LineKind, Operand, Part, Term};

/// What only the back end knows of a block.
pub struct Filled<'a> {
    /// The register for each entry of the list, by its place in the list. `whole` is how the
    /// register is called with an arrangement of lanes.
    pub chosen: &'a [Chosen],
    pub values: &'a [Value],
    /// The size of each type that is a width.
    pub widths: &'a [u64],
}

#[derive(Clone, Debug, Default)]
pub struct Chosen {
    pub name: String,
    pub whole: String,
}

#[derive(Clone, Debug)]
pub enum Value {
    Number(i128),
    /// The name that C has for something, which the linker may know with a prefix.
    Symbol(String),
}

/// A part of the text of an instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    Symbol(String),
}

/// The text of one instruction or label.
pub struct Writing<'a> {
    pieces: Vec<Piece>,
    filled: &'a Filled<'a>,
    /// Where each label is among the lines.
    labels: &'a [usize],
    line: usize,
}

impl Block {
    /// The text of each line.
    pub fn text(&self, filled: &Filled) -> Vec<Vec<Piece>> {
        let mut labels = Vec::new();
        for (index, line) in self.lines.iter().enumerate() {
            if let LineKind::Label(_) = line.kind {
                labels.push(index);
            }
        }
        let mut out = Vec::with_capacity(self.lines.len());
        for (index, line) in self.lines.iter().enumerate() {
            let mut to = Writing {
                pieces: Vec::new(),
                filled,
                labels: &labels,
                line: index,
            };
            match &line.kind {
                LineKind::Label(label) => to.push(&format!("{}:", number_of(*label))),
                LineKind::Inst(inst) => to.inst(self.isa, inst),
            }
            out.push(to.pieces);
        }
        out
    }
}

/// A label is a number, which the assembler lets a file have many times: C may copy the
/// function that the block is in. `0b` and `1b` would be binary numbers, so none has these
/// digits alone.
fn number_of(label: u32) -> u32 {
    200_000 + label
}

impl Writing<'_> {
    pub fn push(&mut self, text: &str) {
        match self.pieces.last_mut() {
            Some(Piece::Text(last)) => last.push_str(text),
            _ => self.pieces.push(Piece::Text(text.to_string())),
        }
    }

    fn inst(&mut self, isa: &dyn Isa, inst: &Inst) {
        for prefix in &inst.prefixes {
            self.push(prefix);
            self.push(" ");
        }
        self.push(&inst.mnemonic);
        for (index, operand) in inst.operands.iter().enumerate() {
            self.push(if index == 0 { " " } else { ", " });
            isa.write(self, operand);
        }
    }

    /// The number that `part` is, when it is one.
    pub fn number(&self, part: &Part) -> Option<i128> {
        match *part {
            Part::Number(value) => Some(value),
            Part::Value(index) => match self.filled.values[index as usize] {
                Value::Number(value) => Some(value),
                Value::Symbol(_) => None,
            },
            _ => None,
        }
    }

    /// `part`, with `sigil` before a number.
    pub fn part(&mut self, part: &Part, sigil: &str) {
        if let Some(value) = self.number(part) {
            self.push(&format!("{sigil}{value}"));
            return;
        }
        match part {
            Part::Reg(_, name) | Part::Word(name) => self.push(name),
            &Part::Chosen(entry) => {
                let name = self.filled.chosen[entry as usize].name.clone();
                self.push(&name);
            }
            &Part::Label(label) => {
                let side = if self.labels[label as usize] < self.line { 'b' } else { 'f' };
                self.push(&format!("{}{side}", number_of(label)));
            }
            &Part::Symbol(index) => {
                if let Value::Symbol(name) = &self.filled.values[index as usize] {
                    self.pieces.push(Piece::Symbol(name.clone()));
                }
            }
            Part::Arranged { reg, how, lane } => {
                match **reg {
                    Part::Chosen(entry) => {
                        let name = self.filled.chosen[entry as usize].whole.clone();
                        self.push(&name);
                    }
                    ref reg => self.part(reg, ""),
                }
                self.push(&format!(".{how}"));
                if let Some(lane) = lane {
                    self.lane(lane);
                }
            }
            Part::Number(_) | Part::Value(_) => unreachable!("it is a number"),
        }
    }

    pub fn lane(&mut self, lane: &Part) {
        self.push("[");
        self.part(lane, "");
        self.push("]");
    }

    /// `{r4-r7, lr}`
    pub fn list(&mut self, regs: &[(Part, Option<Part>)], lane: Option<&Part>, has_caret: bool) {
        self.push("{");
        for (index, (from, to)) in regs.iter().enumerate() {
            if index > 0 {
                self.push(", ");
            }
            self.part(from, "");
            if let Some(to) = to {
                self.push("-");
                self.part(to, "");
            }
        }
        self.push("}");
        if let Some(lane) = lane {
            self.lane(lane);
        }
        if has_caret {
            self.push("^");
        }
    }

    /// The terms that are no numbers, and the sum of those that are.
    pub fn sum<'t>(&self, terms: &'t [Term]) -> (Vec<&'t Term>, Option<i128>) {
        let mut others = Vec::with_capacity(terms.len());
        let mut sum = None;
        for term in terms {
            match self.number(&term.part) {
                Some(value) => {
                    let value = if term.is_minus { value.wrapping_neg() } else { value };
                    sum = Some(sum.unwrap_or(0i128).wrapping_add(value));
                }
                None => others.push(term),
            }
        }
        (others, sum)
    }

    /// The size of the type at `index` among the widths.
    pub fn width(&self, index: u32) -> u64 {
        self.filled.widths[index as usize]
    }

    /// Writes what is the same in every instruction set. `sigil` is before each number.
    pub fn plain(&mut self, operand: &Operand, sigil: &str) {
        match operand {
            Operand::Part(part) => self.part(part, sigil),
            Operand::Writeback(part) => {
                self.part(part, sigil);
                self.push("!");
            }
            Operand::List { regs, lane, caret } => self.list(regs, lane.as_ref(), *caret),
            Operand::Modified { name, amount } => {
                self.push(name);
                self.push(" ");
                self.part(amount, sigil);
            }
            Operand::Masked { reg, mask } => {
                self.part(reg, sigil);
                self.push(mask);
            }
            Operand::Rounding(how) => self.push(&format!("{{{how}}}")),
            Operand::Mem(_) => unreachable!("each instruction set writes an address in its own way"),
        }
    }
}
