//! Interned strings. A `Symbol` is a `u32` index into the `Interner`, so
//! names compare and hash as integers and every distinct name is stored
//! once per compilation.

use crate::fx::HashMap;
use std::{num::NonZeroU32, rc::Rc};

/// Interned string handle. Equality is identity of the interned text. It is one
/// more than the text's index, so an `Option` of it is no larger.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(NonZeroU32);

impl Symbol {
    pub fn index(self) -> usize {
        (self.0.get() - 1) as usize
    }
}

#[derive(Debug, Default)]
pub struct Interner {
    map: HashMap<Rc<str>, Symbol>,
    strings: Vec<Rc<str>>,
}

impl Interner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern(&mut self, text: &str) -> Symbol {
        if let Some(&symbol) = self.map.get(text) {
            return symbol;
        }
        let symbol = Symbol(NonZeroU32::MIN.saturating_add(self.strings.len() as u32));
        let string: Rc<str> = text.into();
        self.strings.push(string.clone());
        self.map.insert(string, symbol);
        symbol
    }

    pub fn get(&self, text: &str) -> Option<Symbol> {
        self.map.get(text).copied()
    }

    pub fn resolve(&self, symbol: Symbol) -> &str {
        &self.strings[symbol.index()]
    }

    pub fn len(&self) -> usize {
        self.strings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.strings.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::Interner;

    #[test]
    fn interning_is_idempotent() {
        let mut interner = Interner::new();
        let a = interner.intern("vec");
        let b = interner.intern("vec");
        let c = interner.intern("List");
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(interner.resolve(c), "List");
        assert_eq!(interner.get("vec"), Some(a));
        assert_eq!(interner.get("Map"), None);
        assert_eq!(interner.len(), 2);
    }
}
