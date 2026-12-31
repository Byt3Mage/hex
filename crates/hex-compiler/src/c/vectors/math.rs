//! Arithmetic on vectors, and lanes made one.

use std::fmt::Write;

use hex_syntax::span::Span;

use super::{
    Code, Vector,
    lanes::{Lanes, cut, join},
};
use crate::{
    c::{Failed, Writer, body, body::Here},
    mir::{BinOp, Mode, Trap, lanes::Reduce},
    target::{Arch, Features},
};
impl Writer<'_> {
    pub(super) fn arithmetic(
        &mut self,
        here: &Here,
        out: &mut String,
        own: Vector,
        op: BinOp,
        (x, y): (&str, &str),
        span: Span,
    ) -> Result<String, Failed> {
        let is_float = own.part.is_float();
        let name = match op {
            BinOp::BitAnd => self.each(own, "and", 2, |part, [x, y, _]| part.bitwise(x, "&", y))?,
            BinOp::BitOr => self.each(own, "or", 2, |part, [x, y, _]| part.bitwise(x, "|", y))?,
            BinOp::BitXor => self.each(own, "xor", 2, |part, [x, y, _]| part.bitwise(x, "^", y))?,
            BinOp::Add(_) if is_float => self.each(own, "add", 2, |_, [x, y, _]| format!("({x} + {y})"))?,
            BinOp::Sub(_) if is_float => self.each(own, "sub", 2, |_, [x, y, _]| format!("({x} - {y})"))?,
            BinOp::Mul(_) if is_float => self.each(own, "mul", 2, |_, [x, y, _]| format!("({x} * {y})"))?,
            BinOp::Div(_) if is_float => self.each(own, "div", 2, |_, [x, y, _]| format!("({x} / {y})"))?,
            BinOp::Rem(_) if is_float => self.rem_floats(own)?,
            BinOp::Add(Mode::Wrapping) => {
                self.each(own, "wrapping_add", 2, |part, [x, y, _]| part.wrapped(x, "+", y))?
            }
            BinOp::Sub(Mode::Wrapping) => {
                self.each(own, "wrapping_sub", 2, |part, [x, y, _]| part.wrapped(x, "-", y))?
            }
            BinOp::Mul(Mode::Wrapping) => {
                self.each(own, "wrapping_mul", 2, |part, [x, y, _]| part.wrapped(x, "*", y))?
            }
            BinOp::Add(Mode::Saturating) => self.saturating_sum(own, "saturating_add", "+")?,
            BinOp::Sub(Mode::Saturating) => self.saturating_sum(own, "saturating_sub", "-")?,
            BinOp::Mul(Mode::Saturating) => self.saturating_mul(own)?,
            BinOp::Add(Mode::Checked) => return self.checked_lanes(here, out, own, "add", (x, y), span),
            BinOp::Sub(Mode::Checked) => return self.checked_lanes(here, out, own, "sub", (x, y), span),
            BinOp::Mul(Mode::Checked) => return self.checked_lanes(here, out, own, "mul", (x, y), span),
            BinOp::Div(Mode::Checked) => return self.divide(here, out, own, true, (x, y), span),
            BinOp::Rem(Mode::Checked) => return self.divide(here, out, own, false, (x, y), span),
            BinOp::Add(_)
            | BinOp::Sub(_)
            | BinOp::Mul(_)
            | BinOp::Div(_)
            | BinOp::Rem(_)
            | BinOp::Shl(_)
            | BinOp::Shr(_)
            | BinOp::Compare(_)
            | BinOp::Concat => return Err(self.failed(format!("`{op:?}` of vectors"))),
        };
        Ok(format!("{name}({x}, {y})"))
    }

    fn rem_floats(&mut self, own: Vector) -> Result<String, Failed> {
        let small = if own.part.bits == 32 { "f" } else { "" };
        self.by_lane(own, "rem", 2, |[x, y, _]| format!("__builtin_fmod{small}({x}, {y})"))
    }

    /// As `each`, one lane after the other
    fn by_lane(
        &mut self,
        own: Vector,
        name: &str,
        count: usize,
        f: impl Fn([&str; 3]) -> String,
    ) -> Result<String, Failed> {
        self.each(own, name, count, |part, values| match part.count {
            0 => f(values),
            count => {
                let lanes = (0..count).map(|index| {
                    let [x, y, z] = values.map(|value| part.at(value, index));
                    f([&x, &y, &z])
                });
                let lanes: Vec<String> = lanes.collect();
                format!("(({}){{{}}})", part.ty(), lanes.join(", "))
            }
        })
    }

    /// A vector `name(x, y)`, once no lane of it is out of range.
    fn checked_lanes(
        &mut self,
        here: &Here,
        out: &mut String,
        own: Vector,
        name: &str,
        (x, y): (&str, &str),
        span: Span,
    ) -> Result<String, Failed> {
        let (ty, part) = (self.ty(own.ty)?, own.part);
        let whole = self.helper(
            own,
            name,
            ("u8", &format!("{ty} *made, {ty} a, {ty} b")),
            |this, code| {
                let flags = part.ints();
                code.line(&format!("{} over = {};", flags.ty(), flags.number(0)));
                for index in 0..own.parts {
                    let [x, y, to] = ["a.", "b.", "made->"].map(|name| format!("{name}p[{index}]"));
                    this.checked_part(code, part, name, (&x, &y), &to);
                }
                let any = this.any_of(part, "over");
                code.line(&format!("return {any};"));
                Ok(())
            },
        )?;
        self.temps += 1;
        let made = format!("t{}", self.temps);
        let _ = writeln!(out, "    {ty} {made};");
        self.trap_if(here, out, &format!("{whole}(&{made}, {x}, {y})"), Trap::Overflow, span);
        Ok(made)
    }

    /// Writes `x op y` to `to`, and adds a flag for each lane that is out of range to `over`.
    fn checked_part(&mut self, code: &mut Code, part: Lanes, name: &str, (x, y): (&str, &str), to: &str) {
        let ints = part.ints();
        match name {
            "add" | "sub" => {
                let op = if name == "add" { "+" } else { "-" };
                code.line(&format!("{to} = {};", part.wrapped(x, op, y)));
                code.line(&format!("over |= {};", Self::is_over(part, op, (x, y), to)));
            }
            _ if (part.count == 0) || (part.bits == 64) => {
                for index in 0..part.len() {
                    let [x, y, over] = [x, y, "over"].map(|value| part.at(value, index));
                    let lane = part.lane();
                    code.line(&format!(
                        "{{ {lane} own; if (__builtin_mul_overflow({x}, {y}, &own)) {over} = ({})-1; {} = own; }}",
                        ints.lane(),
                        part.at(to, index)
                    ));
                }
            }
            _ => {
                code.line(&format!("{to} = {};", part.wrapped(x, "*", y)));
                let wide = part.wide();
                self.use_lanes(wide);
                for first in [0, part.count / 2] {
                    let [x, y, own] = [x, y, to].map(|value| Self::widened(part, value, first));
                    let test = wide.test(&format!("({x} * {y})"), "!=", &own);
                    code.line(&format!("over |= {};", ints.cast(&test)));
                }
            }
        }
    }

    /// The half of the lanes of `value` from `first` on, each twice as large
    fn widened(part: Lanes, value: &str, first: u32) -> String {
        let (half, wide) = (part.count / 2, part.wide());
        match half {
            1 => format!("(({}){{{value}[{first}]}})", wide.ty()),
            _ => format!("__builtin_convertvector({}, {})", cut(value, first, half), wide.ty()),
        }
    }

    /// For each lane of `made`, which is `x op y` without what does not fit, whether something
    /// did not.
    fn is_over(part: Lanes, op: &str, (x, y): (&str, &str), made: &str) -> String {
        let ints = part.ints();
        match (part.is_signed(), op) {
            (false, "+") => part.test(made, "<", x),
            (false, _) => part.test(x, "<", y),
            // The sign is not that of `x`, and both had the same, or in a difference another.
            (true, _) => {
                let [x, y, made] = [x, y, made].map(|value| ints.cast(value));
                let other = if op == "+" { &made } else { &x };
                let signs = format!("(({made} ^ {x}) & ({other} ^ {y}))");
                part.test(&part.cast(&format!("({}){signs}", ints.ty())), "<", &part.number(0))
            }
        }
    }

    fn saturating_sum(&mut self, own: Vector, name: &str, op: &str) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        let part = own.part;
        self.helper(own, name, (&ty, &format!("{ty} a, {ty} b")), |_, code| {
            code.line(&format!("{ty} made;"));
            for index in 0..own.parts {
                let [x, y, to] = ["a", "b", "made"].map(|name| format!("{name}.p[{index}]"));
                code.line(&format!("{to} = {};", part.wrapped(&x, op, &y)));
                let over = Self::is_over(part, op, (&x, &y), &to);
                let end = match (part.is_signed(), op) {
                    // The end on the side of `x`
                    (true, _) => {
                        let is_low = part.test(&x, "<", &part.number(0));
                        part.bitwise(&is_low, "^", &part.number(part.most()))
                    }
                    (false, "+") => part.number(part.most()),
                    (false, _) => part.number(0),
                };
                code.line(&format!("{{ {} over = {over};", part.ints().ty()));
                code.line(&format!("  {to} = {}; }}", part.choose("over", &end, &to)));
            }
            code.line("return made;");
            Ok(())
        })
    }

    fn saturating_mul(&mut self, own: Vector) -> Result<String, Failed> {
        let part = own.part;
        if (part.count == 0) || (part.bits == 64) {
            let (lane, most) = (part.lane(), body::number(part.most()));
            let end = match part.is_signed() {
                true => format!(
                    "(({{x}} < 0) != ({{y}} < 0)) ? ({lane}){} : ",
                    body::number(part.least())
                ),
                false => String::new(),
            };
            return self.by_lane(own, "saturating_mul", 2, |[x, y, _]| {
                let end = end.replace("{x}", x).replace("{y}", y);
                format!("({{ {lane} own; __builtin_mul_overflow({x}, {y}, &own) ? ({end}({lane}){most}) : own; }})")
            });
        }
        let ty = self.ty(own.ty)?;
        let wide = part.wide();
        self.use_lanes(wide);
        let half = self.part_ty(part.of(if part.count == 2 { 0 } else { part.count / 2 }));
        self.helper(own, "saturating_mul", (&ty, &format!("{ty} a, {ty} b")), |_, code| {
            code.line(&format!("{ty} made;"));
            for index in 0..own.parts {
                let mut halves = Vec::new();
                for (first, name) in [(0, "low"), (part.count / 2, "high")] {
                    let [x, y] = ["a", "b"].map(|name| Self::widened(part, &format!("{name}.p[{index}]"), first));
                    let name = format!("{name}{index}");
                    code.line(&format!("{} {name} = {x} * {y};", wide.ty()));
                    let (most, least) = (wide.number(part.most()), wide.number(part.least()));
                    let is_more = wide.test(&name, ">", &most);
                    code.line(&format!("{name} = {};", wide.choose(&is_more, &most, &name)));
                    if part.is_signed() {
                        let is_less = wide.test(&name, "<", &least);
                        code.line(&format!("{name} = {};", wide.choose(&is_less, &least, &name)));
                    }
                    halves.push(match part.count {
                        2 => format!("({half}){name}[0]"),
                        _ => format!("__builtin_convertvector({name}, {half})"),
                    });
                }
                let whole = match part.count {
                    2 => format!("({}){{{}}}", part.ty(), halves.join(", ")),
                    count => join(halves, count / 2),
                };
                code.line(&format!("made.p[{index}] = {whole};"));
            }
            code.line("return made;");
            Ok(())
        })
    }

    /// No processor here divides integers in vectors, so C does it one by one, or multiplies when
    /// it sees what it divides by.
    fn divide(
        &mut self,
        here: &Here,
        out: &mut String,
        own: Vector,
        is_div: bool,
        (x, y): (&str, &str),
        span: Span,
    ) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        let part = own.part;
        self.temps += 1;
        let [a, b] = ["a", "b"].map(|name| format!("{name}{}", self.temps));
        let _ = writeln!(out, "    {ty} {a} = {x}, {b} = {y};");
        let any = self.any_test(own, "any_zero", |part, [x, ..]| part.test(x, "==", &part.number(0)))?;
        self.trap_if(here, out, &format!("{any}({b}, {b})"), Trap::DivideByZero, span);
        if is_div && part.is_signed() {
            // The one quotient that is out of range is that of the least number and -1.
            let any = self.any_test(own, "any_least", |part, [x, y, _]| {
                let (is_least, is_minus) = (
                    part.test(x, "==", &part.number(part.least())),
                    part.test(y, "==", &part.number(-1)),
                );
                part.ints().bitwise(&is_least, "&", &is_minus)
            })?;
            self.trap_if(here, out, &format!("{any}({a}, {b})"), Trap::Overflow, span);
        }
        let name = match is_div {
            true => self.each(own, "div", 2, |part, [x, y, _]| format!("({})({x} / {y})", part.ty()))?,
            // In C, the remainder of the least number and -1 is not defined, and that of 1 is
            // the same, 0.
            false => self.each(own, "rem", 2, |part, [x, y, _]| {
                let by = match part.is_signed() {
                    true => {
                        let is_minus = part.test(y, "==", &part.number(-1));
                        part.choose(&is_minus, &part.number(1), y)
                    }
                    false => y.to_string(),
                };
                format!("({})({x} % {by})", part.ty())
            })?,
        };
        Ok(format!("{name}({a}, {b})"))
    }

    /// `own op by`, of vectors whose lanes may be of two types
    pub(super) fn shift(
        &mut self,
        here: &Here,
        out: &mut String,
        (own, by): (Vector, Vector),
        op: BinOp,
        (x, y): (&str, &str),
        span: Span,
    ) -> Result<String, Failed> {
        let (ty, by_ty, bits) = (self.ty(own.ty)?, self.ty(by.ty)?, i128::from(own.part.bits));
        self.temps += 1;
        let [a, b] = ["a", "b"].map(|name| format!("{name}{}", self.temps));
        let is_saturating = op == BinOp::Shl(Mode::Saturating);
        let limited = match is_saturating {
            // Every larger amount does the same, and this one fits any type.
            true => {
                let name = self.each(by, &format!("limit_{bits}"), 1, |part, [n, ..]| {
                    let most = part.number(bits);
                    part.choose(&part.test(n, ">", &most), &most, n)
                })?;
                format!("{name}({y})")
            }
            false => y.to_string(),
        };
        let _ = writeln!(out, "    {ty} {a} = {x}; {by_ty} {b} = {limited};");
        if !is_saturating {
            let any = self.any_test(by, &format!("any_past_{bits}"), |part, [n, ..]| {
                let ints = part.ints();
                ints.test(&ints.cast(n), ">=", &ints.number(bits))
            })?;
            self.trap_if(here, out, &format!("{any}({b}, {b})"), Trap::Overflow, span);
        }
        let amount = match self.convert_lanes(by, own)? {
            Some(name) => format!("{name}({b})"),
            None => format!("BITS({ty}, {b})"),
        };
        let name = match op {
            BinOp::Shl(Mode::Saturating) => self.each(own, "saturating_shl", 2, |part, [x, n, _]| {
                let ints = part.ints();
                let (zero, most) = (part.number(0), part.number(part.most()));
                let within = ints.bitwise(n, "&", &ints.number(bits - 1));
                let shifted = part.wrapped(x, "<<", &within);
                let back = match part.count {
                    0 => format!("({})({shifted} >> {within})", part.ty()),
                    _ => format!("({shifted} >> {})", part.cast(&within)),
                };
                let is_past = part.test(n, ">=", &part.number(bits));
                let is_lost = part.test(&format!("({back})"), "!=", x);
                let is_over = ints.bitwise(&ints.bitwise(&is_past, "|", &is_lost), "&", &part.test(x, "!=", &zero));
                let end = match part.is_signed() {
                    true => part.bitwise(&part.test(x, "<", &zero), "^", &most),
                    false => most,
                };
                part.choose(&is_over, &end, &shifted)
            })?,
            BinOp::Shl(_) => self.each(own, "shl", 2, |part, [x, n, _]| part.wrapped(x, "<<", n))?,
            _ => self.each(own, "shr", 2, |part, [x, n, _]| format!("({})({x} >> {n})", part.ty()))?,
        };
        Ok(format!("{name}({a}, {amount})"))
    }

    pub(super) fn mul_add(&mut self, own: Vector) -> Result<String, Failed> {
        let part = own.part;
        let small = if part.bits == 32 { "f" } else { "" };
        let one = format!("__builtin_fma{small}");
        let fma = Features::named("fma").unwrap_or(Features::NONE);
        let has_fma = fma.without(self.db.target().features.and(self.context)).is_empty();
        let builtin = match (self.db.target().arch, part.bits, part.count) {
            (Arch::X86_64, 32, 4) if has_fma => "__builtin_ia32_vfmaddps",
            (Arch::X86_64, 32, 8) if has_fma => "__builtin_ia32_vfmaddps256",
            (Arch::X86_64, 32, 16) if has_fma => "FMA_PS512",
            (Arch::X86_64, 64, 2) if has_fma => "__builtin_ia32_vfmaddpd",
            (Arch::X86_64, 64, 4) if has_fma => "__builtin_ia32_vfmaddpd256",
            (Arch::X86_64, 64, 8) if has_fma => "FMA_PD512",
            (Arch::Aarch64, 32, 2) => "__builtin_aarch64_fmav2sf",
            (Arch::Aarch64, 32, 4) => "__builtin_aarch64_fmav4sf",
            (Arch::Aarch64, 64, 2) => "__builtin_aarch64_fmav2df",
            _ => return self.by_lane(own, "mul_add", 3, |[x, y, z]| format!("{one}({x}, {y}, {z})")),
        };
        self.each(own, "mul_add", 3, |_, [x, y, z]| {
            format!("FMA({builtin}, {x}, {y}, {z})")
        })
    }

    /// The lanes of `value` as one, once none of its steps is out of range.
    pub(super) fn reduce(
        &mut self,
        here: &Here,
        out: &mut String,
        own: Vector,
        how: Reduce,
        value: &str,
        span: Span,
    ) -> Result<String, Failed> {
        let is_float = own.part.is_float();
        let is_checked = !is_float && matches!(how, Reduce::By(BinOp::Add(Mode::Checked) | BinOp::Mul(Mode::Checked)));
        let name = match how {
            Reduce::Least => "min",
            Reduce::Greatest => "max",
            Reduce::By(BinOp::Add(Mode::Wrapping)) if !is_float => "wrapping_add",
            Reduce::By(BinOp::Mul(Mode::Wrapping)) if !is_float => "wrapping_mul",
            Reduce::By(BinOp::Add(_)) => "add",
            Reduce::By(BinOp::Mul(_)) => "mul",
            Reduce::By(BinOp::BitAnd) => "and",
            Reduce::By(BinOp::BitOr) => "or",
            Reduce::By(BinOp::BitXor) => "xor",
            Reduce::By(op) => return Err(self.failed(format!("lanes that `{op:?}` makes one"))),
        };
        let (ty, lane) = (self.ty(own.ty)?, own.part.lane());
        let takes = format!("{ty} a, u8 *is_over");
        let whole = self.helper(own, &format!("reduce_{name}"), (lane, &takes), |this, code| {
            for index in 0..own.parts {
                code.line(&format!("{} q{index} = a.p[{index}];", own.part.ty()));
            }
            let mut parts = own.parts;
            while parts > 1 {
                parts /= 2;
                for index in 0..parts {
                    let (x, y) = (format!("q{index}"), format!("q{}", index + parts));
                    this.combine(code, own.part, how, (&x, &y), &x);
                }
            }
            let (mut part, mut name) = (own.part, "q0".to_string());
            // Down to a register that every such processor has
            while part.bytes() > 16 {
                let half = part.of(part.count / 2);
                this.use_lanes(half);
                let [x, y] = [0, half.count].map(|first| cut(&name, first, half.count));
                name = format!("h{}", half.count);
                code.line(&format!("{} {name};", half.ty()));
                this.combine(code, half, how, (&x, &y), &name);
                part = half;
            }
            // In there, each half gets what both give, so nothing else is in it.
            let mut left = part.count;
            while left > 2 {
                left /= 2;
                let turned = Self::turned(part, &name, left);
                this.combine(code, part, how, (&name, &turned), &name);
            }
            match (left, part.is_float()) {
                (0, _) => code.line(&format!("return {name};")),
                (_, true) => {
                    code.line(&format!("{lane} last;"));
                    this.combine(
                        code,
                        part.of(0),
                        how,
                        (&format!("{name}[0]"), &format!("{name}[1]")),
                        "last",
                    );
                    code.line("return last;");
                }
                (_, false) => {
                    let turned = Self::turned(part, &name, 1);
                    this.combine(code, part, how, (&name, &turned), &name);
                    code.line(&format!("return {name}[0];"));
                }
            }
            Ok(())
        })?;
        if !is_checked {
            return Ok(format!("{whole}({value}, 0)"));
        }
        self.temps += 1;
        let (made, over) = (format!("t{}", self.temps), format!("over{}", self.temps));
        let _ = writeln!(out, "    u8 {over} = 0; {lane} {made} = {whole}({value}, &{over});");
        self.trap_if(here, out, &over, Trap::Overflow, span);
        Ok(made)
    }

    /// `value` with each lane where the one `by` after it was
    fn turned(part: Lanes, value: &str, by: u32) -> String {
        let from: Vec<String> = (0..part.count)
            .map(|index| ((index + by) % part.count).to_string())
            .collect();
        format!("__builtin_shufflevector({value}, {value}, {})", from.join(", "))
    }

    /// Writes to `to` what `how` makes of `x` and `y`.
    fn combine(&mut self, code: &mut Code, part: Lanes, how: Reduce, (x, y): (&str, &str), to: &str) {
        let made = match how {
            Reduce::Least => Self::least(part, "<", x, y),
            Reduce::Greatest => Self::least(part, ">", x, y),
            Reduce::By(BinOp::BitAnd) => part.bitwise(x, "&", y),
            Reduce::By(BinOp::BitOr) => part.bitwise(x, "|", y),
            Reduce::By(BinOp::BitXor) => part.bitwise(x, "^", y),
            Reduce::By(op) => {
                let (name, sign) = if let BinOp::Mul(_) = op { ("mul", "*") } else { ("add", "+") };
                match op {
                    _ if part.is_float() => format!("({x} {sign} {y})"),
                    BinOp::Add(Mode::Checked) | BinOp::Mul(Mode::Checked) => {
                        let flags = part.ints();
                        code.line(&format!(
                            "{{ {0} x = {x}, y = {y}; {1} over = {2};",
                            part.ty(),
                            flags.ty(),
                            flags.number(0)
                        ));
                        self.checked_part(code, part, name, ("x", "y"), to);
                        code.line(&format!("  *is_over |= {}; }}", self.any_of(flags, "over")));
                        return;
                    }
                    _ => part.wrapped(x, sign, y),
                }
            }
        };
        code.line(&format!("{to} = {made};"));
    }

    /// `x` or `y`, whichever is first by `op`, one of `<` and `>` (spec 11.8.9)
    pub(super) fn least(part: Lanes, op: &str, x: &str, y: &str) -> String {
        let is_first = part.test(x, op, y);
        if !part.is_float() {
            return part.choose(&is_first, x, y);
        }
        let ints = part.ints();
        // A NaN is first by no comparison. Two that are equal have the same bits, but for the
        // sign of a zero.
        let is_first = ints.bitwise(&is_first, "|", &part.test(y, "!=", y));
        let same = part.bitwise(x, if op == "<" { "|" } else { "&" }, y);
        let other = part.choose(&is_first, x, y);
        part.choose(&part.test(x, "==", y), &same, &other)
    }
}
