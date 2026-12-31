//! Lanes by their indexes, which are known at compile time or not.

use super::{
    Vector,
    lanes::{Kind, Lanes, cut},
};
use crate::c::{Failed, Writer, types::int};

impl Writer<'_> {
    /// A function that takes two vectors like `own`, and gives the lanes `from` of both, one
    /// after the other.
    pub(super) fn shuffle(&mut self, own: Vector, to: Vector, from: &[u32]) -> Result<String, Failed> {
        let (ty, to_ty) = (self.ty(own.ty)?, self.ty(to.ty)?);
        let names: Vec<String> = from.iter().map(|index| index.to_string()).collect();
        let name = format!("shuffle_{}", names.join("_"));
        self.helper(own, &name, (&to_ty, &format!("{ty} a, {ty} b")), |_, code| {
            // The register of either that has the lane, and where it is there
            let place = |index: u32| {
                let (name, own_index) = if index < own.len { ("a", index) } else { ("b", index - own.len) };
                let len = own.part.len();
                (format!("{name}.p[{}]", own_index / len), own_index % len)
            };
            code.line(&format!("{to_ty} made;"));
            for (index, from) in from.chunks(to.part.len() as usize).enumerate() {
                let places: Vec<(String, u32)> = from.iter().map(|&index| place(index)).collect();
                let made = if (own.part.count == 0) || (to.part.count == 0) {
                    let lanes: Vec<String> = places.iter().map(|(part, lane)| own.part.at(part, *lane)).collect();
                    match to.part.count {
                        0 => lanes[0].clone(),
                        _ => format!("({}){{{}}}", to.part.ty(), lanes.join(", ")),
                    }
                } else {
                    of_registers(own.part, &places)
                };
                code.line(&format!("made.p[{index}] = {made};"));
            }
            code.line("return made;");
            Ok(())
        })
    }

    /// A function that takes a vector like `own` as a table, and gives the lanes that one like
    /// `by` says.
    pub(super) fn lookup(&mut self, own: Vector, by: Vector, to: Vector) -> Result<String, Failed> {
        let [ty, by_ty, to_ty] = [self.ty(own.ty)?, self.ty(by.ty)?, self.ty(to.ty)?];
        let name = format!("lookup_{}x{}", by.part.lane(), by.len);
        let (size, bits) = ((own.len * own.part.bits) / 8, own.part.bits);
        // Up to four tables of 16 bytes are asked in turn. More take longer than memory does.
        let is_fast = self.has_table() && (bits == by.part.bits) && (size <= 64) && (by.part.bytes() >= 16);
        self.helper(own, &name, (&to_ty, &format!("{ty} a, {by_ty} from")), |this, code| {
            code.line(&format!("{to_ty} made;"));
            if !is_fast || (own.part.count == 0) {
                // The index is made one that the table has, and then what is not asked for is lost.
                let [bits, at] = [own.part.bits, by.part.bits].map(|bits| int(false, u64::from(bits / 8)));
                let (lane, len) = (own.part.lane(), own.len);
                code.line(&format!("{bits} all[{len}];"));
                code.line("__builtin_memcpy(all, &a, sizeof all);");
                for index in 0..by.len {
                    let [from, made] = [("from", by), ("made", to)].map(|(name, own)| {
                        let len = own.part.len();
                        own.part.at(&format!("{name}.p[{}]", index / len), index % len)
                    });
                    code.line(&format!(
                        "{{ {at} at = {from}; {bits} own = all[at & {}] & -({bits})(at < {len}); {made} = BITS({lane}, own); }}",
                        len - 1
                    ));
                }
                code.line("return made;");
                return Ok(());
            }
            let part = by.part.ints();
            this.use_lanes(part);
            let is_whole = (bits == 32) && (size == 32) && (part.bytes() == 32) && this.has("avx2");
            for index in 0..by.parts {
                code.line(&format!(
                    "{{ {} at = {}, found = {};",
                    part.ty(),
                    part.cast(&format!("from.p[{index}]")),
                    part.number(0)
                ));
                if is_whole {
                    // One instruction takes a lane from anywhere in the register.
                    let ints = part.with(Kind::Signed);
                    let taken = format!(
                        "__builtin_ia32_permvarsi256({}, {})",
                        ints.cast("a.p[0]"),
                        ints.cast("at")
                    );
                    let is_in = part.is_below("at", 8);
                    code.line(&format!("  found = {};", part.bitwise(&part.cast(&taken), "&", &is_in)));
                } else {
                    let each = 128 / bits;
                    for first in (0..own.len).step_by(each as usize) {
                        let table = this.table_of(own, first, part);
                        let found = this.by_lanes_of_table(
                            part,
                            &table,
                            &format!("(at - {})", part.number(first.into())),
                            own.len.min(each),
                        );
                        code.line(&format!("  found |= {found};"));
                    }
                }
                code.line(&format!("  made.p[{index}] = {}; }}", to.part.cast("found")));
            }
            code.line("return made;");
            Ok(())
        })
    }

    /// 16 bytes of the lanes of `a` from `first` on, once for each 16 bytes of `part`. A smaller
    /// vector has any bytes after it.
    fn table_of(&mut self, own: Vector, first: u32, part: Lanes) -> String {
        let bytes = Lanes { kind: Kind::Unsigned, bits: 8, count: part.bytes() };
        self.part_ty(bytes);
        let len = own.part.len();
        let size = own.part.bits / 8;
        let in_register = (first % len) * size;
        let small = Lanes { count: own.part.bytes(), ..bytes };
        self.part_ty(small);
        let from: Vec<String> = (0..part.bytes())
            .map(|byte| ((in_register + (byte % 16)) % small.count).to_string())
            .collect();
        let whole = small.cast(&format!("a.p[{}]", first / len));
        format!("__builtin_shufflevector({whole}, {whole}, {})", from.join(", "))
    }

    /// The lanes of `table` that those of `at` say, and 0 where that is not less than `len`
    fn by_lanes_of_table(&mut self, part: Lanes, table: &str, at: &str, len: u32) -> String {
        let bytes = Lanes { kind: Kind::Unsigned, bits: 8, count: part.bytes() };
        if (part.bits == 8) && (len == 16) {
            return part.cast(&self.by_whole_table(bytes, table, &bytes.cast(at)));
        }
        let size = part.bits / 8;
        // The index of the first byte of each lane goes to all of its bytes, which add their own.
        let mut steps = format!("b_ = at_ << {}; ", size.trailing_zeros());
        let mut by = 8;
        while by < part.bits {
            steps.push_str(&format!("b_ = b_ | (b_ << {by}); "));
            by *= 2;
        }
        let each: Vec<String> = (0..part.bytes()).map(|byte| (byte % size).to_string()).collect();
        let offsets = format!("({}){{{}}}", bytes.ty(), each.join(", "));
        let taken = self.by_table(bytes, table, &format!("(({}) b_ + {offsets})", bytes.ty()));
        let is_in = part.is_below("at_", len);
        format!(
            "({{ {} at_ = {at}, b_; {steps}{}; }})",
            part.ty(),
            part.bitwise(&part.cast(&taken), "&", &is_in)
        )
    }
}

/// The lanes at `places`, each a register like `part` and an index in it, as one register
fn of_registers(part: Lanes, places: &[(String, u32)]) -> String {
    let mut registers: Vec<&str> = Vec::new();
    for (register, _) in places {
        if !registers.contains(&register.as_str()) {
            registers.push(register);
        }
    }
    let shuffled =
        |a: &str, b: &str, lanes: Vec<String>| format!("__builtin_shufflevector({a}, {b}, {})", lanes.join(", "));
    let index_in = |register: &str| registers.iter().position(|&own| own == register).unwrap_or_default();
    if registers.len() <= 2 {
        let second = registers.last().copied().unwrap_or_default();
        let lanes = places.iter().map(|(register, lane)| {
            let start = if register == registers[0] { 0 } else { part.count };
            (start + lane).to_string()
        });
        return shuffled(registers[0], second, lanes.collect());
    }
    // One register after the other gives its lanes. What none gave yet may be anything.
    let mut made = registers[0].to_string();
    for (at, register) in registers.iter().enumerate().skip(1) {
        let mut lanes: Vec<String> = places
            .iter()
            .enumerate()
            .map(|(to, (own, lane))| match index_in(own) {
                own if own == at => (part.count + lane).to_string(),
                0 if at == 1 => lane.to_string(),
                own if own < at => to.to_string(),
                _ => "-1".to_string(),
            })
            .collect();
        lanes.resize(part.count as usize, "-1".to_string());
        made = shuffled(&made, register, lanes);
    }
    match places.len() as u32 {
        count if count == part.count => made,
        count => cut(&format!("({made})"), 0, count),
    }
}
