//! `as` of vectors, and masks for lanes of another type.

use super::{
    Code, Vector,
    lanes::{Kind, Lanes, cut, join},
};
use crate::c::{Failed, Writer};
impl Writer<'_> {
    pub(super) fn cast_mask(&mut self, from: Vector, to: Vector) -> Result<String, Failed> {
        let name = format!("mask_{}", to.part.lane());
        let flags = |own: Vector| own.part.with(Kind::Signed);
        self.regroup(from, to, &name, (flags(from), flags(to)))
    }

    /// The function that converts each lane as `as` does. `None` when the two are of one type.
    pub(super) fn convert_lanes(&mut self, from: Vector, to: Vector) -> Result<Option<String>, Failed> {
        if from.ty == to.ty {
            return Ok(None);
        }
        let name = format!("as_{}", to.part.lane());
        self.regroup(from, to, &name, (from.part, to.part)).map(Some)
    }

    /// Converts the lanes, which are read and written as `parts` say. As many as a register of
    /// each holds are done at once.
    fn regroup(&mut self, from: Vector, to: Vector, name: &str, parts: (Lanes, Lanes)) -> Result<String, Failed> {
        let [from_ty, to_ty] = [self.ty(from.ty)?, self.ty(to.ty)?];
        let group = parts.0.len().min(parts.1.len());
        let count = if parts.0.count == 0 { 0 } else { group };
        let (own, into) = (parts.0.of(count), parts.1.of(count));
        for lanes in [parts.0, parts.1, own, into] {
            self.use_lanes(lanes);
        }
        self.helper(from, name, (&to_ty, &format!("{from_ty} a")), |this, code| {
            code.line(&format!("{to_ty} made;"));
            let mut groups = Vec::new();
            for index in 0..(from.len / group) {
                let first = index * group;
                let whole = parts.0.cast(&format!("a.p[{}]", first / parts.0.len()));
                let value = match group == parts.0.len() {
                    true => whole,
                    false => cut(&whole, first % parts.0.len(), group),
                };
                this.convert_group(code, own, into, &value, &format!("g{index}"));
                groups.push(format!("g{index}"));
            }
            for (index, groups) in groups.chunks((parts.1.len() / group) as usize).enumerate() {
                let whole = join(groups.to_vec(), group);
                code.line(&format!("made.p[{index}] = {};", to.part.cast(&whole)));
            }
            code.line("return made;");
            Ok(())
        })
    }

    /// Declares `name`, the lanes of `value` as those of `into`.
    fn convert_group(&mut self, code: &mut Code, from: Lanes, into: Lanes, value: &str, name: &str) {
        let convert = |value: &str, to: Lanes| match to.count {
            0 => format!("(({}){value})", to.ty()),
            _ => format!("__builtin_convertvector({value}, {})", to.ty()),
        };
        let ty = into.ty();
        if from.is_float() && !into.is_float() {
            // What is out of range becomes 0 first, and then the end of the range that is
            // nearest. Both ends are powers of two, or 0, so they are the same as floats.
            let small = if from.bits == 32 { "f" } else { "" };
            let [least, past] =
                [into.least() as f64, (into.most() + 1) as f64].map(|end| from.all(&format!("{end:e}{small}")));
            code.line(&format!("{} from_{name} = {value};", from.ty()));
            let from_name = format!("from_{name}");
            let is_more = from.test(&from_name, ">=", &past);
            let is_less = from.test(&from_name, "<=", &least);
            let is_nan = from.test(&from_name, "!=", &from_name);
            let flags = from.with(Kind::Signed);
            code.line(&format!(
                "{0} more_{name} = ({0}){is_more}, less_{name} = ({0}){is_less};",
                flags.ty()
            ));
            let outside = format!("(({})(more_{name} | less_{name}) | {is_nan})", from.ints().ty());
            let within = from.choose(&outside, &from.all("0"), &from_name);
            // The processors make an `i32`, and what is smaller of that.
            let middle = Lanes { kind: Kind::Signed, bits: 32, ..into };
            let made = match into.bits < 32 {
                true => {
                    self.part_ty(middle);
                    convert(&convert(&within, middle), into)
                }
                false => convert(&within, into),
            };
            code.line(&format!("{ty} {name} = {made};"));
            let signed = into.with(Kind::Signed);
            for (flag, end) in [("more", into.most()), ("less", into.least())] {
                let flags = match from.bits == into.bits {
                    true => format!("{flag}_{name}"),
                    false => convert(&format!("{flag}_{name}"), signed),
                };
                let flags = into.ints().cast(&flags);
                code.line(&format!("{name} = {};", into.choose(&flags, &into.number(end), name)));
            }
            return;
        }
        let made = match (from.bits == into.bits) && (from.is_float() == into.is_float()) {
            true => into.cast(value),
            false => convert(value, into),
        };
        code.line(&format!("{ty} {name} = {made};"));
    }
}
