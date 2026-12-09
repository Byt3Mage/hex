//! The random source and the mutations. Source text is cut into tokens:
//! runs of letters, digits and `_`, string literals, runs of whitespace,
//! and single characters otherwise. A mutation works on tokens or on whole
//! lines, so most cases still read as programs and reach past the parser.

/// A xorshift generator: fast, and the same cases for the same seed.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        // Zero is the one state xorshift never leaves.
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// A number below `n`, which must not be 0.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % (n as u64)) as usize
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

/// Numbers at the edges of what types hold, put in place of numbers.
const EDGES: &[&str] = &[
    "0",
    "1",
    "-1",
    "2",
    "7",
    "255",
    "256",
    "65536",
    "2147483647",
    "9223372036854775807",
    "-9223372036854775808",
    "18446744073709551615",
    // Past `i8` and `char`, a square past `i64`, and the first values past
    // `i64` that exact arithmetic in types must not wrap.
    "-129",
    "1114112",
    "4000000000",
    "4611686018427387904",
    "9223372036854775808",
];

/// `text` cut into tokens.
pub fn tokens(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut start = 0;
    while start < bytes.len() {
        let first = bytes[start];
        let word = |b: u8| b.is_ascii_alphanumeric() || (b == b'_');
        let end = if word(first) {
            start + bytes[start..].iter().take_while(|&&b| word(b)).count()
        } else if first.is_ascii_whitespace() {
            start + bytes[start..].iter().take_while(|b| b.is_ascii_whitespace()).count()
        } else if first == b'"' {
            // To the closing quote, or the end of the line.
            let rest = &bytes[(start + 1)..];
            let len = rest
                .iter()
                .position(|&b| (b == b'"') || (b == b'\n'))
                .map_or(rest.len(), |i| i + 1);
            start + 1 + len
        } else {
            // One character, whole even when it is not ASCII.
            start + text[start..].chars().next().map_or(1, char::len_utf8)
        };
        out.push(&text[start..end]);
        start = end;
    }
    out
}

/// `base` with 1 to 4 mutations, using `dictionary`'s tokens and `lines`
/// for what they insert.
pub fn mutate(rng: &mut Rng, base: &str, dictionary: &[&str], lines: &[&str]) -> String {
    let mut text = base.to_string();
    for _ in 0..(1 + rng.below(4)) {
        text = once(rng, &text, dictionary, lines);
    }
    text
}

/// One mutation of `text`.
fn once(rng: &mut Rng, text: &str, dictionary: &[&str], lines: &[&str]) -> String {
    if rng.below(4) == 0 {
        return line_mutation(rng, text, lines);
    }
    let mut toks: Vec<&str> = tokens(text);
    let solid: Vec<usize> = (0..toks.len()).filter(|&i| !toks[i].trim().is_empty()).collect();
    if solid.is_empty() {
        return text.to_string();
    }
    let at = *rng.pick(&solid);
    match rng.below(6) {
        0 => {
            toks.remove(at);
        }
        1 => toks.insert(at, toks[at]),
        2 => toks[at] = *rng.pick(dictionary),
        3 => {
            let other = *rng.pick(&solid);
            toks.swap(at, other);
        }
        4 => {
            let numbers: Vec<usize> = solid
                .iter()
                .copied()
                .filter(|&i| toks[i].as_bytes()[0].is_ascii_digit())
                .collect();
            if !numbers.is_empty() {
                let number = *rng.pick(&numbers);
                toks[number] = *rng.pick(EDGES);
            }
        }
        _ => {
            let word = *rng.pick(dictionary);
            toks.insert(at, word);
            toks.insert(at + 1, " ");
        }
    }
    toks.concat()
}

/// `text` with a line deleted, repeated, or taken from `lines`.
fn line_mutation(rng: &mut Rng, text: &str, lines: &[&str]) -> String {
    let mut own: Vec<&str> = text.lines().collect();
    if own.is_empty() {
        return text.to_string();
    }
    let at = rng.below(own.len());
    match rng.below(3) {
        0 => {
            own.remove(at);
        }
        1 => own.insert(at, own[at]),
        _ => own.insert(at, *rng.pick(lines)),
    }
    own.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tokens_cover_the_text() {
        let text = "fn f(x: int): int { \"a b\" + x_1 }é";
        assert_eq!(tokens(text).concat(), text);
        assert_eq!(tokens("x_1 += \"a b\""), ["x_1", " ", "+", "=", " ", "\"a b\""]);
    }

    #[test]
    fn a_seed_gives_the_same_cases() {
        let base = "fn main(): int { 1 + 2 }";
        let dictionary = tokens(base);
        let lines: Vec<&str> = base.lines().collect();
        let run = || {
            let mut rng = Rng::new(7);
            (0..20)
                .map(|_| mutate(&mut rng, base, &dictionary, &lines))
                .collect::<Vec<_>>()
        };
        assert_eq!(run(), run());
    }
}
