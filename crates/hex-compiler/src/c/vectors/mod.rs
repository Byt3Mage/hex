//! Vectors and masks (`mir::lanes`), as the vector types that gcc and clang have.
//!
//! A `simd(T, N)` is a struct of registers `p[0]`, `p[1]`, and so on. How large one is depends
//! on the features of the function that is being written (`Writer::width`), so such a type has
//! a form of its own for each size of register, all laid out alike. Neither compiler splits a
//! vector that is larger than a register well. Where the processor has no registers for
//! vectors, each lane is a number of its own.
//!
//! What an operation does is a small function of C, always inlined, which is written when it is
//! first needed. It takes one register after the other, by `Lanes`, which says how an
//! expression is written for one.
//!
//! - `lanes`: how one register is written.
//! - `math`: arithmetic, and lanes made one.
//! - `methods`: the methods of numbers for each lane.
//! - `shuffles`: lanes by their indexes.
//! - `masks`: what is asked of masks, and masks made of bits.
//! - `convert`: `as`, and masks for lanes of another type.

mod convert;
mod lanes;
mod masks;
mod math;
mod methods;
mod shuffles;

use std::fmt::Write;

use hex_syntax::span::Span;

use super::{Failed, Writer, body::Here, flags::for_features, ops::Known};
use crate::{
    bodies::tree::FnRef,
    eval::info::{Form, Info},
    mir::{BinOp, Compare, Mode, PlaceId, UnOp, lanes::Lanes as What},
    target::{Arch, Features},
    types::ty::TyId,
};
use lanes::{Kind, Lanes};

/// A vector of the program, or that of a mask
#[derive(Clone, Copy)]
struct Vector {
    ty: TyId,
    /// What each of its registers holds, and how many of these there are
    part: Lanes,
    parts: u32,
    /// How many lanes it has
    len: u32,
}

/// How large the registers for vectors are, in bytes, of processors of `arch` with `features`.
/// It is 0 when they have none.
pub fn register_width(arch: Arch, features: Features) -> u64 {
    let has = |names: &[&str]| {
        let mut needed = names.iter().filter_map(|name| Features::named(name));
        needed.all(|needed| needed.without(features).is_empty())
    };
    match arch {
        // Without the last three, lanes of 8 and 16 bits have no such registers.
        Arch::X86_64 if has(&["avx512f", "avx512bw", "avx512dq", "avx512vl"]) => 64,
        // With `avx` alone, integers have none.
        Arch::X86_64 if has(&["avx2"]) => 32,
        Arch::X86_64 | Arch::Aarch64 => 16,
        Arch::Arm | Arch::Riscv32 | Arch::Riscv64 | Arch::Spirv => 0,
    }
}

/// Code that a function of C is made of
#[derive(Default)]
struct Code(String);

impl Code {
    fn line(&mut self, line: &str) {
        let _ = writeln!(self.0, "    {line}");
    }
}

impl Writer<'_> {
    // ---------------------------------------------------------------------
    // Types

    /// Declares the vector type of C for `lanes`, if there is one, and gives its name.
    fn part_ty(&mut self, lanes: Lanes) -> String {
        let name = lanes.ty();
        if (lanes.count > 0) && self.vectors.insert(name.clone()) {
            let _ = writeln!(
                self.out.types,
                "typedef {} {name} __attribute__((vector_size({})));",
                lanes.lane(),
                lanes.bytes()
            );
        }
        name
    }

    /// Declares it and those of the same size and shape that its operations go through.
    fn use_lanes(&mut self, lanes: Lanes) {
        self.part_ty(lanes);
        self.part_ty(lanes.with(Kind::Signed));
        self.part_ty(lanes.with(Kind::Unsigned));
    }

    /// How a vector of `len` lanes, which `lane` tells of, is split in this function.
    fn split(&mut self, ty: TyId, lane: &Info, len: u64) -> Result<Vector, Failed> {
        let kind = match lane.form {
            Form::Float => Kind::Float,
            Form::Int { signed: true, .. } => Kind::Signed,
            Form::Int { signed: false, .. } => Kind::Unsigned,
            _ => return Err(self.failed(format!("a vector of `{}`", self.db.show(lane.ty)))),
        };
        let size = lane.size * len;
        let width = if size > self.base_width { self.width } else { self.base_width };
        let count = match (width, len) {
            (0, _) | (_, 1) => 0,
            _ => size.min(width) / lane.size,
        };
        let part = Lanes {
            kind,
            bits: (lane.size * 8) as u32,
            count: count as u32,
        };
        let parts = (len as u32) / part.len();
        Ok(Vector { ty, part, parts, len: len as u32 })
    }

    /// The type of C for a vector. Those with the same lanes in C, as of `usize` and `u64`, have
    /// one.
    pub(super) fn vector_ty(&mut self, info: &Info, lane: &Info, len: u64) -> Result<String, Failed> {
        self.ty(lane.ty)?;
        let own = self.split(info.ty, lane, len)?;
        self.use_lanes(own.part);
        let name = format!("V{}_{}x{len}", own.parts, own.part.lane());
        if self.vectors.insert(name.clone()) {
            let body = format!("{} p[{}];", own.part.ty(), own.parts);
            self.declare_as(&name, info, "struct", &body);
        }
        Ok(name)
    }

    /// The vector that a value of the type `info` is or holds, and how C gets to it.
    fn vector(&mut self, info: &Info) -> Result<(Vector, &'static str), Failed> {
        match &info.form {
            Form::Vector { lane, len } => Ok((self.split(info.ty, lane, *len)?, "")),
            Form::Struct => {
                let held = self.db.held(info.ty);
                let own = match held.first() {
                    Some(&held) => self.info(held)?,
                    None => return Err(self.failed("a vector".to_string())),
                };
                let Form::Vector { lane, len } = &own.form else {
                    return Err(self.failed(format!("`{}` as a vector", self.db.show(own.ty))));
                };
                Ok((self.split(own.ty, lane, *len)?, ".f0"))
            }
            _ => Err(self.failed(format!("`{}` as a vector", self.db.show(info.ty)))),
        }
    }

    /// The place of lane `index` of the vector `value`.
    pub(super) fn lane(&mut self, info: &Info, value: &str, index: &str) -> Result<String, Failed> {
        let (own, field) = self.vector(info)?;
        let len = own.part.len();
        let (part, lane) = match index.parse::<u32>() {
            Ok(index) => ((index / len).to_string(), (index % len).to_string()),
            Err(_) => (format!("{index} / {len}"), format!("{index} % {len}")),
        };
        Ok(match own.part.count {
            0 => format!("{value}{field}.p[{index}]"),
            _ => format!("{value}{field}.p[{part}][{lane}]"),
        })
    }

    /// The vector of the type `info` at the address `from`, which may be any. A copy of its bytes
    /// would do, but gcc makes one of two halves in a function for some processors.
    pub(super) fn read_vector(&mut self, info: &Info, from: &str) -> Result<String, Failed> {
        let (ty, act) = self.each_register(info, |place, at| format!("{place} = {at};"))?;
        Ok(format!("({{ {ty} made; P at = {from}; {act}made; }})"))
    }

    /// Writes the vector `value` to the address `to`, which may be any.
    pub(super) fn write_vector(&mut self, info: &Info, value: &str, to: &str) -> Result<String, Failed> {
        let (ty, act) = self.each_register(info, |place, at| format!("{at} = {place};"))?;
        Ok(format!("{{ {ty} made = {value}; P at = {to}; {act}}}"))
    }

    /// The type of the vector `info` in C, and what `act` does for each register of `made` and
    /// the one at the address `at` that is like it
    fn each_register(&mut self, info: &Info, act: impl Fn(&str, &str) -> String) -> Result<(String, String), Failed> {
        let (own, _) = self.vector(info)?;
        let ty = self.ty(info.ty)?.to_string();
        let part = own.part.ty();
        let mut acts = format!("typedef {part} Loose __attribute__((aligned(1))); ");
        for index in 0..own.parts {
            acts.push_str(&act(&format!("made.p[{index}]"), &format!("((Loose *)at)[{index}]")));
            acts.push(' ');
        }
        Ok((ty, acts))
    }

    /// The vector of the type `info` with these lanes
    pub(super) fn vector_of(&mut self, info: &Info, lanes: &[String]) -> Result<String, Failed> {
        let (own, _) = self.vector(info)?;
        let parts = lanes.chunks(own.part.len() as usize).map(|part| match own.part.count {
            0 => part.join(", "),
            _ => format!("{{{}}}", part.join(", ")),
        });
        let parts: Vec<String> = parts.collect();
        Ok(format!("({}){{{{{}}}}}", self.ty(info.ty)?, parts.join(", ")))
    }

    // ---------------------------------------------------------------------
    // Operations

    /// Does `what`, for the function `of` if there is one, with `given`, and writes what it gives to `to`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lanes(
        &mut self,
        here: &Here,
        out: &mut String,
        what: What,
        of: Option<FnRef>,
        given: &[Known],
        to: PlaceId,
        span: Span,
    ) -> Result<(), Failed> {
        let result = here.info(to).clone();
        let value = |index: usize| given.get(index).map_or("", |known| known.value.as_str());
        let made = match what {
            What::Splat | What::FromBits => {
                let (own, field) = self.vector(&result)?;
                let name = match what {
                    What::Splat => self.splat(own)?,
                    _ => self.mask_of_bits(own)?,
                };
                self.held(&result, field, format!("{name}({})", value(0)))?
            }
            What::Convert => {
                let ((from, _), (own, _)) = (self.vector(&given[0].info)?, self.vector(&result)?);
                match self.convert_lanes(from, own)? {
                    Some(name) => format!("{name}({})", value(0)),
                    None => value(0).to_string(),
                }
            }
            What::CastMask => {
                let ((from, _), (own, field)) = (self.vector(&given[0].info)?, self.vector(&result)?);
                let made = self.cast_mask(from, own)?;
                self.held(&result, field, format!("{made}({})", value(0)))?
            }
            _ => {
                let (own, _) = self.vector(&given[0].info)?;
                match what {
                    What::Unary(UnOp::Not) => {
                        let name = self.each(own, "not", 1, |part, [x, ..]| {
                            let ones = part.ints().number(part.ints().most());
                            part.bitwise(x, "^", &ones)
                        })?;
                        format!("{name}({})", value(0))
                    }
                    What::Unary(UnOp::Neg(_)) if own.part.is_float() => {
                        let name = self.each(own, "neg", 1, |_, [x, ..]| format!("(-{x})"))?;
                        format!("{name}({})", value(0))
                    }
                    What::Unary(UnOp::Neg(_)) => {
                        let zero = self.splat(own)?;
                        self.arithmetic(
                            here,
                            out,
                            own,
                            BinOp::Sub(Mode::Checked),
                            (&format!("{zero}(0)"), value(0)),
                            span,
                        )?
                    }
                    What::Binary(BinOp::Compare(how)) => {
                        let (_, field) = self.vector(&result)?;
                        let name = self.compare_lanes(own, how)?;
                        self.held(&result, field, format!("{name}({}, {})", value(0), value(1)))?
                    }
                    What::Binary(op @ (BinOp::Shl(_) | BinOp::Shr(_))) => {
                        let (by, _) = self.vector(&given[1].info)?;
                        self.shift(here, out, (own, by), op, (value(0), value(1)), span)?
                    }
                    What::Binary(op) => self.arithmetic(here, out, own, op, (value(0), value(1)), span)?,
                    What::Least | What::Greatest => {
                        let (name, op) = if what == What::Least { ("min", "<") } else { ("max", ">") };
                        let name = self.each_of(own, name, 2, |this, part, [x, y, _]| this.least(part, op, x, y))?;
                        format!("{name}({}, {})", value(0), value(1))
                    }
                    What::Shuffle => {
                        let from = of.and_then(|of| self.db.shuffled(of));
                        let Some(from) = from else { return Err(self.failed("a shuffle".to_string())) };
                        let (to, _) = self.vector(&result)?;
                        format!("{}({}, {})", self.shuffle(own, to, &from)?, value(0), value(1))
                    }
                    What::Lookup => {
                        let ((by, _), (to, _)) = (self.vector(&given[1].info)?, self.vector(&result)?);
                        format!("{}({}, {})", self.lookup(own, by, to)?, value(0), value(1))
                    }
                    What::Select => {
                        let name = self.each(own, "select", 3, |part, [m, x, y]| {
                            let flags = part.ints().cast(m);
                            part.choose(&flags, x, y)
                        })?;
                        format!("{name}({}, {}, {})", value(0), value(1), value(2))
                    }
                    What::Any | What::All => {
                        let name = self.any_lane(own, what == What::All)?;
                        format!("{name}({})", value(0))
                    }
                    What::ToBits => format!("{}({})", self.bits_of_mask(own)?, value(0)),
                    What::Reduce(how) => self.reduce(here, out, own, how, value(0), span)?,
                    What::Splat | What::FromBits | What::Convert | What::CastMask => unreachable!("done above"),
                }
            }
        };
        self.store(here, out, to, &made)
    }

    /// `vector` as a value of the type `info`, which has it in `field`.
    fn held(&mut self, info: &Info, field: &str, vector: String) -> Result<String, Failed> {
        Ok(match field {
            "" => vector,
            _ => format!("({}){{{field} = {vector}}}", self.ty(info.ty)?),
        })
    }

    /// Writes the function of C `name` for the vector `own`, unless there is one, and gives its
    /// whole name. `head` is what it takes, after what it gives, and `body` writes the rest.
    fn helper(
        &mut self,
        own: Vector,
        name: &str,
        (gives, takes): (&str, &str),
        body: impl FnOnce(&mut Self, &mut Code) -> Result<(), Failed>,
    ) -> Result<String, Failed> {
        let name = format!("{name}_{}x{}", own.part.lane(), own.len);
        let key = (name.clone(), self.context);
        let count = self.helpers.len();
        if let Some(&known) = self.helpers.get(&key) {
            return Ok(format!("v{known}_{name}"));
        }
        self.helpers.insert(key, count);
        let whole = format!("v{count}_{name}");
        let mut code = Code::default();
        body(self, &mut code)?;
        let target = match self.context.is_empty() {
            true => String::new(),
            false => for_features(self.db.target().arch, self.context),
        };
        let _ = writeln!(
            self.out.vectors,
            "static inline __attribute__((always_inline)) {target}{gives} {whole}({takes}) {{\n{}}}\n",
            code.0
        );
        Ok(whole)
    }

    /// A function that takes `count` vectors like `own`, `a`, `b`, and `c`, and makes each
    /// register of one from those of the others.
    fn each(
        &mut self,
        own: Vector,
        name: &str,
        count: usize,
        f: impl Fn(Lanes, [&str; 3]) -> String,
    ) -> Result<String, Failed> {
        self.each_of(own, name, count, |_, part, values| f(part, values))
    }

    /// The same, where how it is made depends on what the processors have
    fn each_of(
        &mut self,
        own: Vector,
        name: &str,
        count: usize,
        f: impl Fn(&mut Self, Lanes, [&str; 3]) -> String,
    ) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        let takes: Vec<String> = ["a", "b", "c"][..count]
            .iter()
            .map(|name| format!("{ty} {name}"))
            .collect();
        self.helper(own, name, (&ty, &takes.join(", ")), |this, code| {
            code.line(&format!("{ty} made;"));
            for index in 0..own.parts {
                let [a, b, c] = ["a", "b", "c"].map(|name| format!("{name}.p[{index}]"));
                code.line(&format!("made.p[{index}] = {};", f(this, own.part, [&a, &b, &c])));
            }
            code.line("return made;");
            Ok(())
        })
    }

    fn splat(&mut self, own: Vector) -> Result<String, Failed> {
        let ty = self.ty(own.ty)?;
        self.helper(own, "splat", (&ty, &format!("{} x", own.part.lane())), |_, code| {
            code.line(&format!("{ty} made;"));
            for index in 0..own.parts {
                code.line(&format!("made.p[{index}] = {};", own.part.all("x")));
            }
            code.line("return made;");
            Ok(())
        })
    }

    fn compare_lanes(&mut self, own: Vector, how: Compare) -> Result<String, Failed> {
        let (name, op) = match how {
            Compare::Eq => ("eq", "=="),
            Compare::Ne => ("ne", "!="),
            Compare::Lt => ("lt", "<"),
            Compare::Le => ("le", "<="),
            Compare::Gt => ("gt", ">"),
            Compare::Ge => ("ge", ">="),
        };
        self.each(own, name, 2, |part, [x, y, _]| part.cast(&part.test(x, op, y)))
    }
}
