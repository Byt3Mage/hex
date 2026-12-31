//! How C writes what is done with the lanes of one register, or with one lane alone.

use crate::c::{body, types::int};

/// What is in one register, or a lane alone
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Lanes {
    pub(super) kind: Kind,
    pub(super) bits: u32,
    /// 0 for a lane that is no vector of C
    pub(super) count: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Signed,
    Unsigned,
    Float,
}

impl Lanes {
    pub(super) fn with(self, kind: Kind) -> Lanes {
        Lanes { kind, ..self }
    }

    /// Of the same size, with lanes twice as large and half as many
    pub(super) fn wide(self) -> Lanes {
        Lanes { bits: self.bits * 2, count: self.count / 2, ..self }
    }

    pub(super) fn of(self, count: u32) -> Lanes {
        Lanes { count, ..self }
    }

    pub(super) fn is_float(self) -> bool {
        self.kind == Kind::Float
    }

    pub(super) fn is_signed(self) -> bool {
        self.kind == Kind::Signed
    }

    /// How many lanes it has
    pub(super) fn len(self) -> u32 {
        self.count.max(1)
    }

    pub(super) fn bytes(self) -> u32 {
        (self.bits / 8) * self.len()
    }

    /// The type of a lane
    pub(super) fn lane(self) -> &'static str {
        match self.kind {
            Kind::Float if self.bits == 32 => "f32",
            Kind::Float => "f64",
            kind => int(kind == Kind::Signed, u64::from(self.bits / 8)),
        }
    }

    /// The type of it all, which `Writer::part_ty` declares
    pub(super) fn ty(self) -> String {
        match self.count {
            0 => self.lane().to_string(),
            count => format!("{}x{count}", self.lane()),
        }
    }

    /// The type of the same bits as integers
    pub(super) fn ints(self) -> Lanes {
        self.with(Kind::Unsigned)
    }

    /// The bits of `value` as a value of this type, which is as large.
    pub(super) fn cast(self, value: &str) -> String {
        match self.count {
            0 => format!("BITS({}, {value})", self.ty()),
            _ => format!("(({}){value})", self.ty()),
        }
    }

    /// `value` in every lane
    pub(super) fn all(self, value: &str) -> String {
        match self.count {
            0 => format!("(({}){value})", self.ty()),
            count => {
                let each = vec![format!("({}){value}", self.lane()); count as usize];
                format!("(({}){{{}}})", self.ty(), each.join(", "))
            }
        }
    }

    pub(super) fn number(self, value: i128) -> String {
        self.all(&body::number(value))
    }

    pub(super) fn least(self) -> i128 {
        if self.is_signed() { -(1 << (self.bits - 1)) } else { 0 }
    }

    pub(super) fn most(self) -> i128 {
        (1 << (self.bits - u32::from(self.is_signed()))) - 1
    }

    /// A test of each lane, `x op y`, as lanes of all bits or none, without a sign
    pub(super) fn test(self, x: &str, op: &str, y: &str) -> String {
        let to = self.ints();
        match self.count {
            0 => format!("(({})-(i64)({x} {op} {y}))", to.ty()),
            _ => format!("(({})({x} {op} {y}))", to.ty()),
        }
    }

    /// Whether each lane of `x`, as a number without a sign, is less than `end`, a power of two.
    /// No processor before AVX-512 compares such numbers, but any looks at their bits.
    pub(super) fn is_below(self, x: &str, end: u32) -> String {
        let ints = self.ints();
        let rest = ints.bitwise(x, "&", &ints.number(ints.most() - i128::from(end - 1)));
        ints.test(&rest, "==", &ints.number(0))
    }

    /// The bits of `yes` where those of `flags` are set, and of `no` where they are not. `flags`
    /// is of the type of `test`.
    pub(super) fn choose(self, flags: &str, yes: &str, no: &str) -> String {
        let ints = self.ints();
        match self.count {
            0 => format!("({flags} ? {yes} : {no})"),
            _ => {
                let (yes, no) = (ints.cast(yes), ints.cast(no));
                self.cast(&format!("(({flags} & {yes}) | (~{flags} & {no}))"))
            }
        }
    }

    /// `x op y` of the bits, where the ones that do not fit are lost
    pub(super) fn wrapped(self, x: &str, op: &str, y: &str) -> String {
        let ints = self.ints();
        match self.count {
            0 => {
                let wide = if self.bits == 64 { "u64" } else { "u32" };
                format!("(({})(({wide}){x} {op} ({wide}){y}))", self.ty())
            }
            _ => self.cast(&format!("({} {op} {})", ints.cast(x), ints.cast(y))),
        }
    }

    /// `x op y` of the bits, of lanes of any type
    pub(super) fn bitwise(self, x: &str, op: &str, y: &str) -> String {
        let ints = self.ints();
        self.cast(&format!("({})({} {op} {})", ints.ty(), ints.cast(x), ints.cast(y)))
    }

    /// Lane `index`
    pub(super) fn at(self, value: &str, index: u32) -> String {
        match self.count {
            0 => value.to_string(),
            _ => format!("{value}[{index}]"),
        }
    }
}

/// The lanes from `first` on, `count` of them, of a value of C. They are a vector, or one
/// lane.
pub(super) fn cut(value: &str, first: u32, count: u32) -> String {
    match count {
        1 => format!("{value}[{first}]"),
        _ => {
            let from: Vec<String> = (first..(first + count)).map(|index| index.to_string()).collect();
            format!("__builtin_shufflevector({value}, {value}, {})", from.join(", "))
        }
    }
}

/// Values of C of `count` lanes each, in order, as one
pub(super) fn join(mut values: Vec<String>, mut count: u32) -> String {
    while values.len() > 1 {
        count *= 2;
        let all: Vec<String> = (0..count).map(|index| index.to_string()).collect();
        let pairs = values.chunks(2);
        values = pairs
            .map(|pair| format!("__builtin_shufflevector({}, {}, {})", pair[0], pair[1], all.join(", ")))
            .collect();
    }
    values.pop().unwrap_or_default()
}
