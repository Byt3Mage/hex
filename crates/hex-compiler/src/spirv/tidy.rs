//! Removes what nothing needs from a function: values that are not used, and variables that are
//! only written. Drivers do so too, but each time a program starts, and people read what is left.

use hex_syntax::fx::{HashMap, HashSet};

use super::module::{op, storage};

/// An instruction in the words of a function: where it begins, and how many words it has
#[derive(Clone, Copy)]
struct Instruction {
    at: usize,
    len: usize,
    op: u32,
}

struct Tidy<'a> {
    words: &'a [u32],
    all: Vec<Instruction>,
    /// The instruction that makes each value
    makes: HashMap<u32, usize>,
    /// What writes to each variable of the function, and the pointers into it
    writes: HashMap<u32, Vec<usize>>,
    /// The variable that a pointer is into, or is
    inside: HashMap<u32, u32>,
    is_needed: Vec<bool>,
    /// The values that are needed, whose own ones are not marked yet
    open: Vec<u32>,
    read: HashSet<u32>,
}

/// The words of the variables and then the body of a function, without what is not needed
pub fn tidy(words: &[u32]) -> Vec<u32> {
    let mut all = Vec::new();
    let mut at = 0;
    while at < words.len() {
        let len = (words[at] >> 16).max(1) as usize;
        all.push(Instruction { at, len, op: words[at] & 0xffff });
        at += len;
    }
    let is_needed = vec![false; all.len()];
    let mut tidy = Tidy {
        words,
        all,
        makes: HashMap::default(),
        writes: HashMap::default(),
        inside: HashMap::default(),
        is_needed,
        open: Vec::new(),
        read: HashSet::default(),
    };
    tidy.find();
    tidy.mark();
    let kept = tidy
        .all
        .iter()
        .zip(&tidy.is_needed)
        .filter(|&(_, &is_needed)| is_needed);
    kept.flat_map(|(own, _)| words[own.at..(own.at + own.len)].iter().copied())
        .collect()
}

impl Tidy<'_> {
    fn word(&self, index: usize, word: usize) -> u32 {
        self.words[self.all[index].at + word]
    }

    /// Finds what makes each value, and begins with what is needed by itself.
    fn find(&mut self) {
        for index in 0..self.all.len() {
            let own = self.all[index];
            match own.op {
                op::VARIABLE if self.word(index, 3) == storage::FUNCTION => {
                    let id = self.word(index, 2);
                    self.inside.insert(id, id);
                    self.makes.insert(id, index);
                }
                op::ACCESS_CHAIN => {
                    let id = self.word(index, 2);
                    if let Some(&variable) = self.inside.get(&self.word(index, 3)) {
                        self.inside.insert(id, variable);
                    }
                    self.makes.insert(id, index);
                }
                op::STORE | op::COPY_MEMORY => match self.inside.get(&self.word(index, 1)) {
                    Some(&variable) => self.writes.entry(variable).or_default().push(index),
                    None => self.need(index),
                },
                // One that is volatile has a word more, but it is done as often as it says.
                op::LOAD if (own.len > 4) && ((self.word(index, 4) & 1) != 0) => {
                    self.makes.insert(self.word(index, 2), index);
                    self.need(index);
                }
                _ if makes_only(own.op) => _ = self.makes.insert(self.word(index, 2), index),
                op::LABEL => self.is_needed[index] = true,
                op::ATOMIC_LOAD
                | op::ATOMIC_EXCHANGE
                | op::ATOMIC_COMPARE_EXCHANGE
                | op::ATOMIC_I_ADD
                | op::ATOMIC_I_SUB
                | op::ATOMIC_AND
                | op::ATOMIC_OR
                | op::ATOMIC_XOR => {
                    self.makes.insert(self.word(index, 2), index);
                    self.need(index);
                }
                _ => self.need(index),
            }
        }
    }

    /// Says that the instruction is needed, and all that it uses. A number in it that is no value
    /// may be taken for one, which then only stays.
    fn need(&mut self, index: usize) {
        if std::mem::replace(&mut self.is_needed[index], true) {
            return;
        }
        let own = self.all[index];
        self.open
            .extend_from_slice(&self.words[(own.at + 1)..(own.at + own.len)]);
        if let op::LOAD | op::COPY_MEMORY = own.op {
            let from = self.word(index, if own.op == op::LOAD { 3 } else { 2 });
            if let Some(&variable) = self.inside.get(&from)
                && self.read.insert(variable)
                && let Some(writes) = self.writes.remove(&variable)
            {
                writes.into_iter().for_each(|write| self.need(write));
            }
        }
    }

    fn mark(&mut self) {
        while let Some(id) = self.open.pop() {
            if let Some(&index) = self.makes.get(&id) {
                self.need(index);
            }
        }
    }
}

/// Whether an instruction does nothing but make a value
fn makes_only(op: u32) -> bool {
    matches!(op, op::UNDEF | op::EXT_INST | op::LOAD)
        || (op::COMPOSITE_CONSTRUCT..=op::BIT_COUNT).contains(&op)
        || (op::WAVE_ALL..=op::WAVE_F_MAX).contains(&op)
}
