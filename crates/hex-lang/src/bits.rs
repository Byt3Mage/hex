//! A fixed-size set of small numbers, such as locals, blocks, or move
//! paths, stored one bit each in 64-bit words, so unions, intersections,
//! and differences of whole sets take one operation per 64 members.

/// A set of the numbers below the length it was made with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bits(Box<[u64]>);

impl Bits {
    /// An empty set of the numbers below `len`.
    pub fn new(len: usize) -> Bits {
        Bits(vec![0; len.div_ceil(64)].into_boxed_slice())
    }

    pub fn has(&self, n: usize) -> bool {
        (self.0[n / 64] & (1 << (n % 64))) != 0
    }

    pub fn set(&mut self, n: usize) {
        self.0[n / 64] |= 1 << (n % 64);
    }

    pub fn clear(&mut self, n: usize) {
        self.0[n / 64] &= !(1 << (n % 64));
    }

    /// Adds every member of `other`, giving whether any was new.
    pub fn union(&mut self, other: &Bits) -> bool {
        let mut changed = false;
        for (word, &more) in self.0.iter_mut().zip(other.0.iter()) {
            changed |= (more & !*word) != 0;
            *word |= more;
        }
        changed
    }

    /// Makes this set `gen` together with the members of `through` that
    /// are not in `kill`, giving whether it changed.
    pub fn assign_transfer(&mut self, gen_set: &Bits, through: &Bits, kill: &Bits) -> bool {
        let mut changed = false;
        for (((word, &g), &t), &k) in self
            .0
            .iter_mut()
            .zip(gen_set.0.iter())
            .zip(through.0.iter())
            .zip(kill.0.iter())
        {
            let new = g | (t & !k);
            changed |= new != *word;
            *word = new;
        }
        changed
    }

    /// The members, in increasing order.
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(index, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                if rest == 0 {
                    return None;
                }
                let bit = rest.trailing_zeros() as usize;
                // Clears the lowest set bit.
                rest &= rest - 1;
                Some((index * 64) + bit)
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Bits;

    #[test]
    fn members_cross_word_boundaries() {
        let mut a = Bits::new(130);
        a.set(0);
        a.set(63);
        a.set(64);
        a.set(129);
        assert_eq!(a.iter().collect::<Vec<_>>(), [0, 63, 64, 129]);
        a.clear(63);
        assert!(!a.has(63) && a.has(64));
        let mut b = Bits::new(130);
        assert!(b.union(&a));
        assert!(!b.union(&a));
    }

    #[test]
    fn transfer_is_gen_and_what_passes_through() {
        let (mut gen_set, mut through, mut kill) = (Bits::new(70), Bits::new(70), Bits::new(70));
        gen_set.set(1);
        through.set(2);
        through.set(68);
        kill.set(2);
        let mut out = Bits::new(70);
        assert!(out.assign_transfer(&gen_set, &through, &kill));
        assert_eq!(out.iter().collect::<Vec<_>>(), [1, 68]);
        assert!(!out.assign_transfer(&gen_set, &through, &kill));
    }
}
