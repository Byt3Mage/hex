//! The hash the compiler's tables use: the Fx hash, fast and the same on
//! every run, and the `HashMap` and `HashSet` built on it. Every key the
//! compiler hashes is its own data, mostly small ids, so the protection
//! against chosen keys that the standard library's hasher pays for buys
//! nothing here.
//!
//! A table made with `HashMap::default()` (not `HashMap::new()`, which only
//! the standard hasher has) uses it.

use std::hash::{BuildHasherDefault, Hash, Hasher};

/// A `HashMap` hashed with `FxHasher`.
pub type HashMap<K, V> = std::collections::HashMap<K, V, Fx>;

/// A `HashSet` hashed with `FxHasher`.
pub type HashSet<T> = std::collections::HashSet<T, Fx>;

/// Builds `FxHasher`s, for tables declared with it.
pub type Fx = BuildHasherDefault<FxHasher>;

/// The Fx hasher: one rotate, xor, and multiply per word.
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.add(u64::from(n));
    }

    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.add(u64::from(n));
    }

    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

/// The Fx hash of `value`.
pub fn hash_of<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = FxHasher::default();
    value.hash(&mut hasher);
    hasher.finish()
}
