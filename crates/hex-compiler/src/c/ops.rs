//! Arithmetic, comparisons, conversions, and intrinsics (spec 9.3, 9.5, 13.2).
//!
//! An integer of a width that C has no type for is kept in the next larger one,
//! with its sign, as everywhere. What is computed is cut back to its width.

use std::{fmt::Write, rc::Rc};

use hex_syntax::span::Span;

use super::{Failed, Writer, body::Here, types, types::int};
use crate::{
    bodies::tree::FnRef,
    eval::info::{Form, Info},
    mir::{BinOp, Compare, Convert, Mode, PlaceId, Trap, UnOp, instance::Intrinsic},
    types::{
        sets,
        ty::{Arg, TraitRefId, TyId, TyKind},
    },
};

/// The value of an operand, and what is known of its type.
#[derive(Clone, Debug)]
pub struct Known {
    pub value: String,
    pub info: Rc<Info>,
}

/// An integer type of the program, as it is kept in C.
#[derive(Clone, Copy, Debug)]
struct Int {
    signed: bool,
    bits: u32,
    bytes: u64,
}

impl Int {
    fn of(info: &Info) -> Option<Int> {
        let (signed, bits) = match info.form {
            Form::Int { signed, bits } => (signed, bits),
            Form::Union(ref tags) => (tags.signed, tags.bits),
            Form::Bool => (false, 8),
            Form::Char => (false, 32),
            _ => return None,
        };
        Some(Int { signed, bits, bytes: info.size })
    }

    fn ty(self) -> &'static str {
        int(self.signed, self.bytes)
    }

    /// The type without a sign in which no operation overflows: C widens the
    /// smaller ones to an `int`, which has a sign.
    fn wide(self) -> &'static str {
        if self.bytes == 8 { "u64" } else { "u32" }
    }

    fn is_whole(self) -> bool {
        u64::from(self.bits) == (self.bytes * 8)
    }

    /// The low bits of `value`, as a number of this type.
    fn cut(self, value: &str) -> String {
        let ty = self.ty();
        let up = 64 - self.bits;
        match (self.is_whole(), self.signed) {
            (true, _) => format!("(({ty})({value}))"),
            (false, true) => format!("(({ty})((i64)((u64)({value}) << {up}) >> {up}))"),
            (false, false) => format!("(({ty})((u64)({value}) & {}ull))", u64::MAX >> up),
        }
    }

    fn least(self) -> i128 {
        if self.signed { -(1 << (self.bits - 1)) } else { 0 }
    }

    fn most(self) -> i128 {
        (1 << (self.bits - u32::from(self.signed))) - 1
    }

    fn number(self, value: i128) -> String {
        format!("({}){}", self.ty(), super::body::number(value))
    }
}

impl Writer<'_> {
    fn no_operator(&mut self, info: &Info) -> Failed {
        self.failed(format!("arithmetic on `{}`", self.db.show(info.ty)))
    }

    pub fn unary(
        &mut self,
        here: &Here,
        out: &mut String,
        op: UnOp,
        own: &Known,
        to: &Info,
        span: Span,
    ) -> Result<String, Failed> {
        let value = &own.value;
        Ok(match (op, &own.info.form) {
            (UnOp::Neg(_), Form::Float) => format!("(-{value})"),
            (UnOp::Not, Form::Bool) => format!("(u8)({value} ^ 1)"),
            (UnOp::Neg(mode), Form::Int { .. }) => {
                let zero = Known { value: "0".to_string(), info: own.info.clone() };
                self.binary(here, out, BinOp::Sub(mode), &zero, own, to, span)?
            }
            (UnOp::Not, Form::Int { .. }) => {
                let int = Int::of(&own.info).ok_or(Failed)?;
                int.cut(&format!("~{value}"))
            }
            _ => return Err(self.no_operator(&own.info)),
        })
    }

    /// The value of `a op b`. What checks it is written to `out` first.
    #[allow(clippy::too_many_arguments)]
    pub fn binary(
        &mut self,
        here: &Here,
        out: &mut String,
        op: BinOp,
        a: &Known,
        b: &Known,
        to: &Info,
        span: Span,
    ) -> Result<String, Failed> {
        if let BinOp::Compare(how) = op {
            return self.compare(how, a, b);
        }
        let (x, y) = (&a.value, &b.value);
        if let Form::Float = a.info.form {
            let small = if a.info.size == 4 { "f" } else { "" };
            return Ok(match op {
                BinOp::Add(_) => format!("({x} + {y})"),
                BinOp::Sub(_) => format!("({x} - {y})"),
                BinOp::Mul(_) => format!("({x} * {y})"),
                BinOp::Div(_) => format!("({x} / {y})"),
                BinOp::Rem(_) => format!("__builtin_fmod{small}({x}, {y})"),
                _ => return Err(self.no_operator(&a.info)),
            });
        }
        let (Some(int), Some(by)) = (Int::of(&a.info), Int::of(&b.info)) else {
            return Err(self.no_operator(&a.info));
        };
        let (ty, wide) = (int.ty(), int.wide());
        let sign = |op: &str| int.cut(&format!("({wide}){x} {op} ({wide}){y}"));
        Ok(match op {
            BinOp::Add(mode) => self.checked(here, out, "add", "+", mode, int, (x, y), span)?,
            BinOp::Sub(mode) => self.checked(here, out, "sub", "-", mode, int, (x, y), span)?,
            BinOp::Mul(mode) => self.checked(here, out, "mul", "*", mode, int, (x, y), span)?,
            BinOp::Div(mode) | BinOp::Rem(mode) => {
                let is_div = matches!(op, BinOp::Div(_));
                let sign = if is_div { "/" } else { "%" };
                // The remainder of the least number and -1 is 0 in every mode, and nothing in C.
                if (mode == Mode::Unchecked) && (is_div || !int.signed) {
                    return Ok(format!("(({ty})({x} {sign} {y}))"));
                }
                if mode != Mode::Unchecked {
                    self.trap_if(here, out, &format!("{y} == 0"), Trap::DivideByZero, span);
                }
                if !int.signed {
                    return Ok(format!("(({ty})({x} {sign} {y}))"));
                }
                // The one quotient that is out of range is that of the least
                // number and -1.
                let special = match (is_div, mode) {
                    (false, _) => "0".to_string(),
                    (true, Mode::Checked) => {
                        let test = format!("({y} == -1) && ({x} == {})", int.number(int.least()));
                        self.trap_if(here, out, &test, Trap::Overflow, span);
                        return Ok(format!("(({ty})({x} / {y}))"));
                    }
                    (true, Mode::Saturating) => {
                        format!(
                            "({x} == {}) ? {} : -{x}",
                            int.number(int.least()),
                            int.number(int.most())
                        )
                    }
                    (true, _) => int.cut(&format!("0 - ({wide}){x}")),
                };
                format!("(({ty})(({y} == -1) ? ({special}) : ({x} {sign} {y})))")
            }
            BinOp::Shl(Mode::Saturating) => {
                let bits = by.number_of_bits(int.bits);
                let shifted = int.cut(&format!("({wide}){x} << {y}"));
                let end = match int.signed {
                    true => format!("({x} < 0) ? {} : {}", int.number(int.least()), int.number(int.most())),
                    false => int.number(int.most()),
                };
                format!(
                    "(({ty})(({x} == 0) ? 0 : (({y} < {bits}) && (({shifted} >> {y}) == {x})) ? {shifted} : ({end})))"
                )
            }
            BinOp::Shl(mode) | BinOp::Shr(mode) => {
                if mode != Mode::Unchecked {
                    let test = format!("(u64){y} >= {}", int.bits);
                    self.trap_if(here, out, &test, Trap::Overflow, span);
                }
                match op {
                    BinOp::Shl(_) => int.cut(&format!("({wide}){x} << {y}")),
                    _ => format!("(({ty})({x} >> {y}))"),
                }
            }
            BinOp::BitAnd => sign("&"),
            BinOp::BitOr => sign("|"),
            BinOp::BitXor => sign("^"),
            BinOp::Compare(_) | BinOp::Concat => {
                let _ = to;
                return Err(self.no_operator(&a.info));
            }
        })
    }

    pub fn trap_if(&mut self, here: &Here, out: &mut String, test: &str, trap: Trap, span: Span) {
        let at = self.shown_place(here, span);
        let _ = writeln!(out, "    if (UNLIKELY({test})) trap({}, {at});", trap.code());
    }

    /// `x op y`, where `op` is the sign of a sum, a difference, or a product, and
    /// `name` its name in the builtins of C.
    #[allow(clippy::too_many_arguments)]
    fn checked(
        &mut self,
        here: &Here,
        out: &mut String,
        name: &str,
        op: &str,
        mode: Mode,
        int: Int,
        (x, y): (&str, &str),
        span: Span,
    ) -> Result<String, Failed> {
        let (ty, wide) = (int.ty(), int.wide());
        let (least, most) = (int.number(int.least()), int.number(int.most()));
        let builtin = |to: &str| format!("__builtin_{name}_overflow(({ty}){x}, ({ty}){y}, &{to})");
        Ok(match mode {
            Mode::Wrapping => int.cut(&format!("({wide}){x} {op} ({wide}){y}")),
            // The compiler may take it that there is no overflow.
            Mode::Unchecked if int.signed => format!("(({ty})({x} {op} {y}))"),
            Mode::Unchecked => int.cut(&format!("({wide}){x} {op} ({wide}){y}")),
            Mode::Checked => {
                self.temps += 1;
                let made = format!("t{}", self.temps);
                let mut test = builtin(&made);
                if !int.is_whole() {
                    let _ = write!(test, " || ({made} < {least}) || ({made} > {most})");
                }
                let _ = writeln!(out, "    {ty} {made};");
                self.trap_if(here, out, &test, Trap::Overflow, span);
                made
            }
            Mode::Saturating => {
                let low = match (int.signed, name) {
                    (false, "sub") => "1".to_string(),
                    (false, _) => "0".to_string(),
                    (true, "add") => format!("{y} < 0"),
                    (true, "sub") => format!("{y} > 0"),
                    (true, _) => format!("({x} < 0) != ({y} < 0)"),
                };
                let mut test = builtin("made");
                if !int.is_whole() {
                    let _ = write!(test, " || (made < {least}) || (made > {most})");
                }
                format!("({{ {ty} made; ({test}) ? (({low}) ? {least} : {most}) : made; }})")
            }
        })
    }

    fn compare(&mut self, how: Compare, a: &Known, b: &Known) -> Result<String, Failed> {
        let (x, y) = (&a.value, &b.value);
        let sign = match how {
            Compare::Eq => "==",
            Compare::Ne => "!=",
            Compare::Lt => "<",
            Compare::Le => "<=",
            Compare::Gt => ">",
            Compare::Ge => ">=",
        };
        let join = if how == Compare::Eq { "&&" } else { "||" };
        Ok(match (&a.info.form, how) {
            (Form::Wide(_), Compare::Eq | Compare::Ne) => {
                format!("(u8)(({x}.p {sign} {y}.p) {join} ({x}.n {sign} {y}.n))")
            }
            (Form::Object { .. }, Compare::Eq | Compare::Ne) => {
                format!("(u8)(({x}.p {sign} {y}.p) {join} (ID({x}.v[0]) {sign} ID({y}.v[0])))")
            }
            (Form::Wide(_) | Form::Object { .. }, _) => return Err(self.no_operator(&a.info)),
            _ => format!("(u8)({x} {sign} {y})"),
        })
    }

    // ---------------------------------------------------------------------
    // Conversions

    pub fn convert(&mut self, how: Convert, own: &Known, to: &Info) -> Result<String, Failed> {
        let value = &own.value;
        Ok(match how {
            Convert::Number => self.convert_number(own, to)?,
            Convert::Pointer => match (&own.info.form, &to.form) {
                (Form::Wide(_) | Form::Object { .. }, Form::Thin(_)) => format!("{value}.p"),
                _ => value.clone(),
            },
            Convert::Expose => match own.info.form {
                Form::Wide(_) | Form::Object { .. } => format!("(W){value}.p"),
                _ => format!("(W){value}"),
            },
            Convert::Slice => {
                let &Form::Thin(array) = &own.info.form else { return Err(self.no_operator(&own.info)) };
                let Form::Array { len, .. } = self.info(array)?.form else {
                    return Err(self.no_operator(&own.info));
                };
                format!("(S){{{value}, {len}}}")
            }
            Convert::Object => {
                let (&Form::Thin(ty), &Form::Object { traits, .. }) = (&own.info.form, &to.form) else {
                    return Err(self.no_operator(&own.info));
                };
                let mut tables = Vec::new();
                for of in self.listed(traits) {
                    let table = self.vtable(crate::eval::Vtable { ty, of })?;
                    tables.push(format!("(const W *){table}"));
                }
                format!("({}){{{value}, {{{}}}}}", self.ty(to.ty)?, tables.join(", "))
            }
            Convert::Upcast => {
                let (&Form::Object { to: hidden, traits: from }, &Form::Object { traits, .. }) =
                    (&own.info.form, &to.form)
                else {
                    return Err(self.no_operator(&own.info));
                };
                if from == traits {
                    return Ok(value.clone());
                }
                let mut tables = Vec::new();
                for of in self.listed(traits) {
                    let Some((index, word)) = self.upcast(from, of, hidden) else {
                        return Err(self.no_operator(to));
                    };
                    tables.push(match word {
                        None => format!("from.v[{index}]"),
                        Some(word) => format!("(const W *)WORD(from.v[{index}], {word})"),
                    });
                }
                format!(
                    "({{ {} from = {value}; ({}){{from.p, {{{}}}}}; }})",
                    self.ty(own.info.ty)?,
                    self.ty(to.ty)?,
                    tables.join(", ")
                )
            }
        })
    }

    /// The trait of each vtable in a pointer to an `any(...)` of these: a bare
    /// `any` has one for no trait.
    fn listed(&self, traits: hex_syntax::list::List<TraitRefId>) -> Vec<Option<TraitRefId>> {
        let traits = self.db.types.list(traits);
        match traits.is_empty() {
            true => vec![None],
            false => traits.iter().copied().map(Some).collect(),
        }
    }

    fn convert_number(&mut self, own: &Known, to: &Info) -> Result<String, Failed> {
        let value = &self.with_range(own)?;
        let ty = self.ty(to.ty)?;
        if let Form::Float = to.form {
            return Ok(format!("({ty}){value}"));
        }
        let Some(int) = Int::of(to) else { return Err(self.no_operator(to)) };
        if let Form::Float = own.info.form {
            // Both are powers of two, or 0, so they are the same as floats.
            let (least, past) = (int.least() as f64, (int.most() + 1) as f64);
            let small = if own.info.size == 4 { "f" } else { "" };
            return Ok(format!(
                "TO_INT({ty}, {value}, {least:e}{small}, {past:e}{small}, {}, {})",
                int.number(int.least()),
                int.number(int.most())
            ));
        }
        Ok(int.cut(value))
    }

    /// The value of `own`. That of a pattern type is one of its set, which the C compiler is
    /// told, so that it leaves out the checks that this answers.
    fn with_range(&mut self, own: &Known) -> Result<String, Failed> {
        let value = own.value.clone();
        let TyKind::Pattern { base, .. } = self.db.types.kind(own.info.ty) else { return Ok(value) };
        let ty = self.ty(base)?;
        let test = self.is_in("own", own.info.ty)?;
        Ok(format!(
            "({{ {ty} own = {value}; if (!({test})) __builtin_unreachable(); own; }})"
        ))
    }

    /// Whether `value`, a number of the type that the pattern type `ty` is on, is one of `ty`.
    fn is_in(&mut self, value: &str, ty: TyId) -> Result<String, Failed> {
        let info = self.info(ty)?;
        let (Some(int), Some(ranges)) = (Int::of(&info), sets::ranges(self.db, ty)) else {
            return Err(self.no_operator(&info));
        };
        let test = |(start, end): sets::Known| match start == (end - 1) {
            true => format!("({value} == {})", int.number(start)),
            false => {
                let (from, to) = (int.number(start), int.number(end - 1));
                format!("(({value} >= {from}) && ({value} <= {to}))")
            }
        };
        match ranges.is_empty() {
            true => Ok("0".to_string()),
            false => Ok(ranges.into_iter().map(test).collect::<Vec<_>>().join(" || ")),
        }
    }

    // ---------------------------------------------------------------------
    // Intrinsics

    /// Does `intrinsic`, the function `of` of `core`, and writes what it gives to
    /// `to`.
    #[allow(clippy::too_many_arguments)]
    pub fn intrinsic(
        &mut self,
        here: &Here,
        out: &mut String,
        intrinsic: Intrinsic,
        of: FnRef,
        given: &[Known],
        to: PlaceId,
        span: Span,
    ) -> Result<(), Failed> {
        let result = here.info(to).clone();
        if intrinsic.has_lanes()
            && let Form::Vector { .. } = given[0].info.form
        {
            let made = self.each_lane(intrinsic, given)?;
            return self.store(here, out, to, &made);
        }
        let value = |index: usize| given.get(index).map_or("0", |known| known.value.as_str());
        let (a, b, c, d) = (value(0), value(1), value(2), value(3));
        let int = given.first().and_then(|known| Int::of(&known.info));
        let small = if given.first().is_some_and(|known| known.info.size == 4) { "f" } else { "" };
        let ty = match result.size {
            0 => Rc::from("void"),
            _ => self.ty(result.ty)?,
        };
        // The bits of an integer without its sign.
        let bits = |int: Int, value: &str| format!("((u64)({value}) & {}ull)", u64::MAX >> (64 - int.bits));
        let signed = types::int(true, self.db.target().word_bytes());
        let need = |this: &mut Self| int.ok_or_else(|| this.failed("an intrinsic on what is no integer".to_string()));
        let made = match intrinsic {
            Intrinsic::SizeOf => format!("{}ull", self.ty_arg(of)?.size),
            Intrinsic::AlignOf => format!("{}ull", self.ty_arg(of)?.align),
            Intrinsic::TypeName => {
                let ty = self.named_ty(of)?;
                let name = self.db.show(ty);
                format!("(S){{{}, {}}}", self.text(&name), name.len())
            }
            Intrinsic::IntType
            | Intrinsic::StructType
            | Intrinsic::UnionType
            | Intrinsic::TupleType
            | Intrinsic::OptionalOf
            | Intrinsic::ResultOf
            | Intrinsic::OwnOf
            | Intrinsic::RawOf
            | Intrinsic::RawMutOf
            | Intrinsic::ArrayOf => return Err(self.failed("a type that is made when the program runs".to_string())),
            Intrinsic::TypeId => {
                let ty = self.named_ty(of)?;
                let id = self.db.type_id(ty);
                match result.form {
                    Form::Struct => format!("({ty}){{{id}ull}}", ty = self.ty(result.ty)?),
                    _ => format!("{id}ull"),
                }
            }
            // Only code that is never compiled has these.
            Intrinsic::QuoteScope
            | Intrinsic::QuoteText
            | Intrinsic::QuotePut
            | Intrinsic::NewTokens
            | Intrinsic::LiteralTokens
            | Intrinsic::JoinTokens
            | Intrinsic::HasTokens
            | Intrinsic::NextToken
            | Intrinsic::TokenText
            | Intrinsic::TokensSource
            | Intrinsic::TokensPart
            | Intrinsic::ReadTokens
            | Intrinsic::GivenItem
            | Intrinsic::NameTokens
            | Intrinsic::DocTokens
            | Intrinsic::TextTokens
            | Intrinsic::ShownTokens
            | Intrinsic::FailAt
            | Intrinsic::FailInText
            | Intrinsic::FailAtCall => return self.act(out, "__builtin_unreachable();"),
            Intrinsic::Leak | Intrinsic::NoteText | Intrinsic::NoteEnd | Intrinsic::MakeStatic => return Ok(()),
            Intrinsic::TargetArch => format!("{}", self.db.target().arch as u32),
            Intrinsic::TargetOs => format!("{}", self.db.target().os as u32),
            Intrinsic::TargetFeatures => format!("{}ull", self.db.target().features.bits()),
            Intrinsic::IsComptime => "0".to_string(),
            Intrinsic::ShaderCode => {
                let what = "a shader is made while the program runs; one is only made as a part of a constant, or of \
                            what is after `comptime`";
                return Err(self.wrong(what.to_string(), here.file, Some(span)));
            }
            Intrinsic::ShaderVariable | Intrinsic::ShaderAddress | Intrinsic::ShaderReport => {
                let what = format!(
                    "memory of the GPU is reached in a program for `{}`; only a shader can read and write it",
                    self.db.target().arch.name()
                );
                return Err(self.wrong(what, here.file, Some(span)));
            }
            Intrinsic::ShaderLeave | Intrinsic::ShaderHasChecks | Intrinsic::ShaderWave | Intrinsic::ShaderMath => {
                let what = format!(
                    "what only a shader can do is reached in a program for `{}`",
                    self.db.target().arch.name()
                );
                return Err(self.wrong(what, here.file, Some(span)));
            }
            Intrinsic::Expect => {
                // What it is usually is an argument that is known at compile time.
                let mut args = self.db.types.list(of.args).iter().filter_map(|&arg| match arg {
                    Arg::Value(value) => Some(value),
                    _ => None,
                });
                let value = args.next().and_then(|value| self.db.types.value(value).as_constant());
                format!("({ty})__builtin_expect({a}, {})", value.unwrap_or(0))
            }
            Intrinsic::Unreachable => return self.act(out, "__builtin_unreachable();"),
            Intrinsic::Assume => return self.act(out, &format!("if (!{a}) __builtin_unreachable();")),
            Intrinsic::Bitcast => match result.size {
                0 => return Ok(()),
                _ => format!("BITS({ty}, {a})"),
            },

            Intrinsic::Same => match given[0].info.form {
                Form::Wide(_) => format!("(({a}.p == {b}.p) && ({a}.n == {b}.n))"),
                Form::Object { .. } => format!("({a}.p == {b}.p)"),
                _ => format!("({a} == {b})"),
            },

            Intrinsic::Panic => {
                let at = self.shown_place(here, span);
                return self.act(out, &format!("trap_with({}, {a}, {at});", Trap::Panic.code()));
            }
            Intrinsic::OutOfBounds => return self.trap_now(here, out, Trap::Bounds, span),
            Intrinsic::CharBoundary => return self.trap_now(here, out, Trap::CharBoundary, span),
            Intrinsic::OutOfMemory => return self.trap_now(here, out, Trap::OutOfMemory, span),
            Intrinsic::Overflow => return self.trap_now(here, out, Trap::Overflow, span),

            Intrinsic::Len => format!("{a}.n"),
            Intrinsic::Read | Intrinsic::ReadVolatile | Intrinsic::ReadUnaligned if result.size == 0 => return Ok(()),
            Intrinsic::Read => format!("(*({ty} *){a})"),
            Intrinsic::ReadVolatile => format!("(*(volatile {ty} *){a})"),
            Intrinsic::ReadUnaligned if matches!(result.form, Form::Vector { .. }) => self.read_vector(&result, a)?,
            Intrinsic::ReadUnaligned => {
                format!("({{ {ty} made; __builtin_memcpy(&made, {a}, sizeof made); made; }})")
            }
            Intrinsic::Write | Intrinsic::WriteVolatile | Intrinsic::WriteUnaligned => {
                let own = given[1].info.clone();
                if own.size == 0 {
                    return Ok(());
                }
                if (intrinsic == Intrinsic::WriteUnaligned) && matches!(own.form, Form::Vector { .. }) {
                    let act = self.write_vector(&own, b, a)?;
                    return self.act(out, &act);
                }
                let ty = self.ty(own.ty)?;
                let act = match intrinsic {
                    Intrinsic::Write => format!("*({ty} *){a} = {b};"),
                    Intrinsic::WriteVolatile => format!("*(volatile {ty} *){a} = {b};"),
                    _ => format!("{{ {ty} from = {b}; __builtin_memcpy({a}, &from, sizeof from); }}"),
                };
                return self.act(out, &act);
            }
            Intrinsic::Copy | Intrinsic::CopyApart => {
                let size = self.ty_arg(of)?.size;
                let name = if intrinsic == Intrinsic::Copy { "memmove" } else { "memcpy" };
                return self.act(out, &format!("__builtin_{name}({b}, {a}, {c} * {size}ull);"));
            }
            Intrinsic::CompareBytes => format!("__builtin_memcmp({a}, {b}, {c})"),
            Intrinsic::Offset => match self.ty_arg(of)?.size {
                0 => a.to_string(),
                size => format!("(P)((u8 *){a} + ({b} * ({signed}){size}))"),
            },
            Intrinsic::WrappingOffset => {
                let size = self.ty_arg(of)?.size;
                format!("(P)((W){a} + ((W){b} * (W){size}ull))")
            }
            Intrinsic::Slice => format!("(S){{{a}, {b}}}"),
            Intrinsic::PtrFromAddr => format!("(P)(W){a}"),
            Intrinsic::Dangling => format!("(P)(W){}ull", self.ty_arg(of)?.align),
            Intrinsic::Prefetch => {
                let own = given.first().map(|known| known.info.clone());
                let start = if own.is_some_and(|own| own.size > self.db.target().word_bytes()) { ".p" } else { "" };
                return self.act(out, &format!("__builtin_prefetch({a}{start});"));
            }
            Intrinsic::HeapAlloc | Intrinsic::HeapFree | Intrinsic::HeapResize => {
                self.uses_heap = true;
                match intrinsic {
                    Intrinsic::HeapAlloc => format!("heap_alloc({a}, {b})"),
                    Intrinsic::HeapFree => return self.act(out, &format!("heap_free({a}, {b}, {c});")),
                    _ => format!("heap_resize({a}, {b}, {c}, {d})"),
                }
            }

            // `core` checks the orders, which are the numbers of C's.
            Intrinsic::Fence => return self.act(out, &format!("__atomic_thread_fence({a});")),
            Intrinsic::AtomicLoad => format!("__atomic_load_n(({ty} *){a}, {b})"),
            Intrinsic::AtomicStore => {
                let ty = self.ty(given[1].info.ty)?;
                return self.act(out, &format!("__atomic_store_n(({ty} *){a}, {b}, {c});"));
            }
            Intrinsic::AtomicSwap => format!("__atomic_exchange_n(({ty} *){a}, {b}, {c})"),
            Intrinsic::AtomicCompareExchange => {
                let own = self.ty(given[1].info.ty)?;
                let e = value(4);
                format!(
                    "({{ {own} was = {b}; u8 done = __atomic_compare_exchange_n(({own} *){a}, &was, {c}, 0, {d}, {e}); \
                     ({ty}){{ .f0 = was, .f1 = done }}; }})"
                )
            }
            Intrinsic::AtomicAdd => format!("__atomic_fetch_add(({ty} *){a}, {b}, {c})"),
            Intrinsic::AtomicSub => format!("__atomic_fetch_sub(({ty} *){a}, {b}, {c})"),
            Intrinsic::AtomicAnd => format!("__atomic_fetch_and(({ty} *){a}, {b}, {c})"),
            Intrinsic::AtomicOr => format!("__atomic_fetch_or(({ty} *){a}, {b}, {c})"),
            Intrinsic::AtomicXor => format!("__atomic_fetch_xor(({ty} *){a}, {b}, {c})"),

            Intrinsic::Lanes(what) => return self.lanes(here, out, what, Some(of), given, to, span),
            Intrinsic::Cast => self.convert_number(&given[0], &result)?,
            Intrinsic::IsIn => {
                let ty = self.named_ty(of)?;
                format!("(u8)({})", self.is_in(a, ty)?)
            }
            Intrinsic::NarrowUnchecked => a.to_string(),
            Intrinsic::CountOnes => format!("({ty})__builtin_popcountll({})", bits(need(self)?, a)),
            Intrinsic::LeadingZeros => {
                let int = need(self)?;
                let own = bits(int, a);
                format!(
                    "({ty})({own} ? (__builtin_clzll({own}) - {}) : {})",
                    64 - int.bits,
                    int.bits
                )
            }
            Intrinsic::TrailingZeros => {
                let int = need(self)?;
                let own = bits(int, a);
                format!("({ty})({own} ? __builtin_ctzll({own}) : {})", int.bits)
            }
            Intrinsic::SwapBytes => {
                let int = need(self)?;
                int.cut(&format!("__builtin_bswap64({}) >> {}", bits(int, a), 64 - int.bits))
            }
            Intrinsic::ReverseBits => {
                let int = need(self)?;
                int.cut(&format!("reverse_bits({}) >> {}", bits(int, a), 64 - int.bits))
            }
            Intrinsic::RotateLeft | Intrinsic::RotateRight => {
                let int = need(self)?;
                let (left, right) = match intrinsic {
                    Intrinsic::RotateLeft => ("<<", ">>"),
                    _ => (">>", "<<"),
                };
                let turned = int.cut(&format!(
                    "(from {left} by) | (from {right} (({0} - by) % {0}))",
                    int.bits
                ));
                format!(
                    "({{ u64 from = {}; u32 by = (u64){b} % {}; {turned}; }})",
                    bits(int, a),
                    int.bits
                )
            }
            Intrinsic::OverflowingAdd | Intrinsic::OverflowingSub | Intrinsic::OverflowingMul => {
                let int = need(self)?;
                let name = match intrinsic {
                    Intrinsic::OverflowingAdd => "add",
                    Intrinsic::OverflowingSub => "sub",
                    _ => "mul",
                };
                let own = int.ty();
                let test = format!("__builtin_{name}_overflow({a}, {b}, &made)");
                match int.is_whole() {
                    true => format!("({{ {own} made; u8 over = {test}; ({ty}){{ .f0 = made, .f1 = over }}; }})"),
                    false => format!(
                        "({{ {own} made; u8 over = {test}; {own} cut = {}; \
                         ({ty}){{ .f0 = cut, .f1 = over | (cut != made) }}; }})",
                        int.cut("made")
                    ),
                }
            }
            Intrinsic::WideningMul => {
                let int = need(self)?;
                let (low, up) = (int.cut("low"), 64 - int.bits);
                let high = match up {
                    0 => int.cut("high"),
                    _ => int.cut(&format!("(high << {up}) | (low >> {})", int.bits)),
                };
                format!(
                    "({{ u64 a = {}, b = {}, low = a * b, high = upper_half(a, b); ({ty}){{ .f0 = {low}, .f1 = {high} }}; }})",
                    bits(int, a),
                    bits(int, b)
                )
            }
            Intrinsic::UncheckedNeg => self.unary(here, out, UnOp::Neg(Mode::Unchecked), &given[0], &result, span)?,
            Intrinsic::UncheckedAdd
            | Intrinsic::UncheckedSub
            | Intrinsic::UncheckedMul
            | Intrinsic::UncheckedDiv
            | Intrinsic::UncheckedRem
            | Intrinsic::UncheckedShl
            | Intrinsic::UncheckedShr => {
                let mode = Mode::Unchecked;
                let op = match intrinsic {
                    Intrinsic::UncheckedAdd => BinOp::Add(mode),
                    Intrinsic::UncheckedSub => BinOp::Sub(mode),
                    Intrinsic::UncheckedMul => BinOp::Mul(mode),
                    Intrinsic::UncheckedDiv => BinOp::Div(mode),
                    Intrinsic::UncheckedRem => BinOp::Rem(mode),
                    Intrinsic::UncheckedShl => BinOp::Shl(mode),
                    _ => BinOp::Shr(mode),
                };
                self.binary(here, out, op, &given[0], &given[1], &result, span)?
            }

            Intrinsic::Sqrt => format!("__builtin_sqrt{small}({a})"),
            Intrinsic::Floor => format!("__builtin_floor{small}({a})"),
            Intrinsic::Ceil => format!("__builtin_ceil{small}({a})"),
            Intrinsic::Round => format!("__builtin_round{small}({a})"),
            Intrinsic::Trunc => format!("__builtin_trunc{small}({a})"),
            Intrinsic::Abs => format!("__builtin_fabs{small}({a})"),
            Intrinsic::CopySign => format!("__builtin_copysign{small}({a}, {b})"),
            Intrinsic::MulAdd => format!("__builtin_fma{small}({a}, {b}, {c})"),
        };
        match result.size {
            0 => Ok(()),
            _ => self.store(here, out, to, &made),
        }
    }

    fn act(&mut self, out: &mut String, act: &str) -> Result<(), Failed> {
        let _ = writeln!(out, "    {act}");
        Ok(())
    }

    fn trap_now(&mut self, here: &Here, out: &mut String, trap: Trap, span: Span) -> Result<(), Failed> {
        let at = self.shown_place(here, span);
        self.act(out, &format!("trap({}, {at});", trap.code()))
    }

    /// The first type among the arguments of `of`.
    fn named_ty(&mut self, of: FnRef) -> Result<TyId, Failed> {
        let args = self.db.types.list(of.args).iter();
        match args.copied().find_map(Arg::as_ty) {
            Some(ty) => Ok(ty),
            None => Err(self.failed(format!("`{}` without a type", self.db.path(of.def)))),
        }
    }

    fn ty_arg(&mut self, of: FnRef) -> Result<Rc<Info>, Failed> {
        let ty = self.named_ty(of)?;
        self.info(ty)
    }
}

impl Int {
    /// `bits`, as a number that one of this type is compared with.
    fn number_of_bits(self, bits: u32) -> String {
        self.number(bits.into())
    }
}
