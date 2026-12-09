//! Generic functions whose results are arrays of computed lengths, and
//! checks of each call's length against one computed here, apart from the
//! compiler.
//!
//! Function `len{k}` takes a type `T` (bounded by `Copy`) and, now and
//! then, a `comptime N: int`, and returns `[T; L]`, where `L` is integer
//! arithmetic on literals, `N` and `@sizeof(T)`. Its body is `[x; L]`, or
//! a call of an earlier such function with a comptime argument computed
//! from `N`; its `L` is then that function's length with the argument put
//! in for `N`, written out in full. The calls pass `N` as a literal, as
//! arithmetic, or as a call computed at compile time, with `T` inferred
//! from the value or given with `N` as explicit generic arguments.
//!
//! Each call is checked twice: by the type of the local it is bound to,
//! `[E; n]` with the length computed here, which the compiler must accept;
//! and by the array's `len()` when it runs, which prints `MISMATCH` if it
//! differs. Both ways of running print alike, so a case that prints
//! `MISMATCH` is a bug of its own (`case::WRONG_LENGTH`).

use std::fmt::Write;

use crate::mutate::Rng;

/// What a run prints when an array's length is not the one computed here.
pub const MISMATCH: &str = "LENGTH-MISMATCH";

/// The largest length a call may have, so arrays stay small.
const LONGEST: i64 = 64;

/// The largest value any part of a length may have on the way, so nothing
/// overflows at compile time.
const LARGEST: i64 = 4096;

/// The types of the elements, as written, with a value of each and its
/// size, computed by hand: `?int` is a tag and an `int`, `S0` three `int`
/// fields, `[int; 4]` four `int`s.
const ELEMS: &[(&str, &str, i64)] = &[
    ("int", "7", 8),
    ("bool", "true", 1),
    ("u8", "(5 as u8)", 1),
    ("i32", "(5 as i32)", 4),
    ("?int", "le_opt", 16),
    ("[int; 4]", "le_arr", 32),
    ("S0", "le_s0", 24),
];

/// The locals that hold the values of `ELEMS` no literal can write.
const VALUES: &str = "    let le_opt: ?int = 3;
    let le_arr: [int; 4] = [1, 2, 3, 4];
    let le_s0 = S0 { a: 1, b: 2, c: 3 };
";

/// A length: integer arithmetic on literals, `N` and `@sizeof(T)`. Only
/// what keeps it at least 0: no subtraction, and division and remainder
/// by positive literals only.
#[derive(Clone)]
enum Len {
    Lit(i64),
    N,
    SizeOfT,
    Add(Box<Len>, Box<Len>),
    Mul(Box<Len>, Box<Len>),
    Div(Box<Len>, i64),
    Rem(Box<Len>, i64),
}

impl Len {
    /// A random length of depth at most `depth`, naming `N` only when
    /// `with_n`.
    fn random(rng: &mut Rng, depth: usize, with_n: bool) -> Len {
        let leaf = depth == 0;
        match if leaf { rng.below(3) } else { rng.below(7) } {
            0 => Len::Lit(rng.below(5) as i64),
            1 if with_n => Len::N,
            1 | 2 => Len::SizeOfT,
            3 => Len::Add(
                Box::new(Len::random(rng, depth - 1, with_n)),
                Box::new(Len::random(rng, depth - 1, with_n)),
            ),
            4 => Len::Mul(
                Box::new(Len::random(rng, depth - 1, with_n)),
                Box::new(Len::random(rng, depth - 1, with_n)),
            ),
            5 => Len::Div(Box::new(Len::random(rng, depth - 1, with_n)), 1 + (rng.below(4) as i64)),
            _ => Len::Rem(Box::new(Len::random(rng, depth - 1, with_n)), 2 + (rng.below(5) as i64)),
        }
    }

    /// The length as written, every operation bracketed.
    fn text(&self) -> String {
        match self {
            Len::Lit(n) => n.to_string(),
            Len::N => "N".to_string(),
            Len::SizeOfT => "@sizeof(T)".to_string(),
            Len::Add(a, b) => format!("({} + {})", a.text(), b.text()),
            Len::Mul(a, b) => format!("({} * {})", a.text(), b.text()),
            Len::Div(a, d) => format!("({} / {d})", a.text()),
            Len::Rem(a, d) => format!("({} % {d})", a.text()),
        }
    }

    /// The length with `arg` put in for `N`.
    fn with_n(&self, arg: &Len) -> Len {
        match self {
            Len::N => arg.clone(),
            Len::Lit(_) | Len::SizeOfT => self.clone(),
            Len::Add(a, b) => Len::Add(Box::new(a.with_n(arg)), Box::new(b.with_n(arg))),
            Len::Mul(a, b) => Len::Mul(Box::new(a.with_n(arg)), Box::new(b.with_n(arg))),
            Len::Div(a, d) => Len::Div(Box::new(a.with_n(arg)), *d),
            Len::Rem(a, d) => Len::Rem(Box::new(a.with_n(arg)), *d),
        }
    }

    /// The length for `N` = `n` and `@sizeof(T)` = `size`, or `None` when
    /// any part of it is past `LARGEST`.
    fn eval(&self, n: i64, size: i64) -> Option<i64> {
        let value = match self {
            Len::Lit(v) => *v,
            Len::N => n,
            Len::SizeOfT => size,
            Len::Add(a, b) => a.eval(n, size)?.checked_add(b.eval(n, size)?)?,
            Len::Mul(a, b) => a.eval(n, size)?.checked_mul(b.eval(n, size)?)?,
            Len::Div(a, d) => a.eval(n, size)? / d,
            Len::Rem(a, d) => a.eval(n, size)? % d,
        };
        (value <= LARGEST).then_some(value)
    }
}

/// One generated function, `len{k}`.
struct LenFn {
    /// The length of its result, as its signature writes it.
    len: Len,
    /// Whether it takes `comptime N: int`.
    comptime_n: bool,
    /// The earlier function its body calls, with the comptime argument
    /// it passes, when it takes one; `None` for a body of `[x; L]`.
    inner: Option<(usize, Option<Len>)>,
}

impl LenFn {
    /// The length of a call with `N` = `n` and elements of `size` bytes,
    /// found by following the calls rather than from the written length,
    /// or `None` when a part of it, or an argument on the way, is past
    /// `LARGEST`.
    fn expected(fns: &[LenFn], k: usize, n: i64, size: i64) -> Option<i64> {
        match &fns[k].inner {
            None => fns[k].len.eval(n, size),
            Some((j, None)) => LenFn::expected(fns, *j, n, size),
            Some((j, Some(arg))) => LenFn::expected(fns, *j, arg.eval(n, size)?, size),
        }
    }
}

/// The comptime argument of a call, as written, with its value.
fn comptime_arg(rng: &mut Rng, n: i64, explicit: bool) -> String {
    // An explicit generic argument is a value a type can hold, so no call.
    match if explicit { rng.below(2) } else { rng.below(3) } {
        0 => n.to_string(),
        1 => {
            let a = rng.below((n as usize) + 1) as i64;
            format!("({a} + {})", n - a)
        }
        _ if (n % 2) == 0 => format!("len_twice({})", n / 2),
        _ => format!("(len_twice({}) + 1)", n / 2),
    }
}

/// The declarations of the generic functions, and the statements that call
/// and check them, to put at the start of `main`, indented one level.
pub fn lengths(rng: &mut Rng) -> (String, String) {
    let mut fns: Vec<LenFn> = Vec::new();
    for k in 0..(1 + rng.below(4)) {
        let comptime_n = rng.below(4) != 0;
        let earlier: Vec<usize> = (0..k).collect();
        let inner = match earlier.is_empty() || (rng.below(2) == 0) {
            true => None,
            false => {
                let j = *rng.pick(&earlier);
                let arg = fns[j].comptime_n.then(|| Len::random(rng, 1, comptime_n));
                Some((j, arg))
            }
        };
        let len = match &inner {
            None => Len::random(rng, 2, comptime_n),
            Some((j, None)) => fns[*j].len.clone(),
            Some((j, Some(arg))) => fns[*j].len.with_n(arg),
        };
        fns.push(LenFn { len, comptime_n, inner });
    }

    let mut decls = String::from("fn len_twice(n: int): int { n * 2 }\n");
    for (k, f) in fns.iter().enumerate() {
        let len = f.len.text();
        let n_param = if f.comptime_n { "comptime N: int, " } else { "" };
        let body = match &f.inner {
            None => format!("[x; {len}]"),
            Some((j, None)) => format!("len{j}(x)"),
            Some((j, Some(arg))) => format!("len{j}({}, x)", arg.text()),
        };
        let _ = writeln!(
            decls,
            "fn len{k}<T: type(Copy)>({n_param}x: T): [T; {len}] {{ {body} }}"
        );
    }

    let mut checks = String::from(VALUES);
    for call in 0..(2 + rng.below(4)) {
        let k = rng.below(fns.len());
        let &(elem, value, size) = rng.pick(ELEMS);
        // A few tries for an `N` whose length is small enough.
        let found = (0..8).find_map(|_| {
            let n = rng.below(9) as i64;
            LenFn::expected(&fns, k, n, size)
                .filter(|len| *len <= LONGEST)
                .map(|len| (n, len))
        });
        let Some((n, expected)) = found else { continue };
        let explicit = rng.below(2) == 0;
        let arg = comptime_arg(rng, n, explicit);
        let written = match (fns[k].comptime_n, explicit) {
            (true, true) => format!("len{k}<{elem}, {arg}>({arg}, {value})"),
            (true, false) => format!("len{k}({arg}, {value})"),
            (false, true) => format!("len{k}<{elem}>({value})"),
            (false, false) => format!("len{k}({value})"),
        };
        let _ = writeln!(checks, "    let lr{call}: [{elem}; {expected}] = {written};");
        let _ = writeln!(
            checks,
            "    if lr{call}.len() != {expected} {{ @println(\"{MISMATCH}: {written} has {{lr{call}.len()}}, not {expected}\"); }}"
        );
    }
    (decls, checks)
}
