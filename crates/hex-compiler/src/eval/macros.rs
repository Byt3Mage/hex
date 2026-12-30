//! What `core::macros` has the compiler do. A list of tokens is a number here
//! (`macros::code`), and a place in one is the number of a piece of it.

use hex_syntax::{lexer::tokenize, parser::Part, span::Span, token::TokenKind, tt};

use super::{
    Pointer, Run, Stop, To, Why,
    code::Argument,
    info::{Form, Info},
    run::Machine,
    values::{Given, Meta},
};
use crate::{
    db::Db,
    describe::What,
    diagnostics::{Diagnostic, DiagnosticKind},
    eval::EvalErrorKind,
    macros::{Gap, Mark, Piece, Token, Written, has_tokens, part_of},
    mir::instance::{Code, Intrinsic},
    resolve::is_name,
    source::FileId,
    types::ty::TyKind,
};

/// What `next_token` says a token is, as `core::macros` numbers it. 0 is for none.
fn kind_number(kind: TokenKind) -> u64 {
    match kind {
        tt![ident] => 1,
        tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![c_str_lit] => 3,
        tt!['('] | tt!['['] | tt!['{'] => 5,
        kind if kind.is_keyword() => 2,
        _ => 4,
    }
}

/// Two numbers, of 32 bits each
fn pair(high: u64, low: u64) -> Given {
    word((high << 32) | low)
}

fn word(number: u64) -> Given {
    Given::One(Pointer::number(number))
}

impl Machine<'_> {
    pub fn macro_intrinsic(&mut self, intrinsic: Intrinsic, given: [Given; 5], args: &[Argument]) -> Run<Given> {
        let mut numbers = [0; 5];
        for (index, number) in numbers.iter_mut().enumerate() {
            if let Some(own) = args.get(index)
                && let Form::Int { .. } = own.info.form
            {
                *number = self.as_number(given[index], &own.info)? as u32;
            }
        }
        let [a, b, c, d, e] = numbers;
        Ok(match intrinsic {
            Intrinsic::QuoteScope => {
                let own = self.db.def(self.db.env_of(self.around()?.def));
                let (file, module) = (own.file, own.module);
                word(self.db.macros.quote(a, file, module).into())
            }
            Intrinsic::NewTokens => word(self.db.new_list().into()),
            Intrinsic::QuoteText => {
                self.db.add_quoted(a, b, Span::new(c, d));
                Given::Nothing
            }
            Intrinsic::QuotePut => {
                self.db.add_put(a, b, c, Span::new(d, e));
                Given::Nothing
            }
            Intrinsic::LiteralTokens => word(self.literal(given[0], &args[0].info)?.into()),
            Intrinsic::JoinTokens => word(self.db.joined(a, b).into()),
            Intrinsic::HasTokens => word(has_tokens(&self.db.all_of(a)).into()),
            Intrinsic::NextToken => word(self.next_token(a, b)),
            Intrinsic::TokenText => {
                let text = match self.db.all_of(a).get(b as usize) {
                    Some(Piece::Token(token)) => self.db.token_text(token).to_string(),
                    _ => String::new(),
                };
                self.given_text(&text)
            }
            Intrinsic::TokensSource => {
                let text = self.db.source_of_list(a);
                self.given_text(&text)
            }
            Intrinsic::TokensPart => {
                let pieces = self.db.all_of(a);
                let part = if b < c { part_of(&pieces, b, c - 1) } else { Vec::new() };
                word(self.db.list(part).into())
            }
            Intrinsic::ReadTokens => {
                let (part, next) = self.db.read_part(a, b, c).map_err(|error| self.db.stopped(*error))?;
                pair(part.into(), next.into())
            }
            Intrinsic::GivenItem => {
                let root = self.db.package_items(Db::CORE).root;
                let of = self.db.described(What::Item(a), root);
                let data = self.db.value_of(Code::Fn(of)).ok_or(Stop::Failed)?;
                Given::Memory { pointer: Pointer::to(To::Data(data)), moved: false }
            }
            Intrinsic::NameTokens => {
                let text = self.text(given[0])?;
                let is_fresh = self.as_number(given[1], &args[1].info)? != 0;
                let bare = text.strip_prefix('\'').unwrap_or(&text);
                if !is_name(bare) {
                    return Err(Why::Macro(format!("`{text}` is not a name")).into());
                }
                let Some((at, ..)) = self.db.running_call() else { return Err(Stop::Failed) };
                let text = match is_fresh {
                    true => {
                        let name = self.db.interner.intern(&text);
                        self.db.unused(name)
                    }
                    false => text,
                };
                word(self.db.made_list(&text, at).into())
            }
            Intrinsic::DocTokens => {
                let line = self.text(given[0])?;
                let Some((at, ..)) = self.db.running_call() else { return Err(Stop::Failed) };
                word(self.db.doc_list(&line, at).into())
            }
            Intrinsic::TextTokens => {
                let list = match d {
                    0 => self.db.code_in_text(a, b, c).map_err(|error| self.db.stopped(*error))?,
                    _ => self.db.text_in_text(a, b, c),
                };
                word(list.into())
            }
            Intrinsic::ShownTokens => word(self.db.shown_in_text(a, b, c, d).into()),
            Intrinsic::FailAt => {
                let message = self.text(given[2])?;
                let (file, span) = self.db.token_place(a, b);
                return self.fails(file, span, message);
            }
            Intrinsic::FailInText => {
                let message = self.text(given[2])?;
                let (file, span) = self.db.place_in_text(a, b, b + 1);
                return self.fails(file, span, message);
            }
            Intrinsic::FailAtCall => {
                let message = self.text(given[0])?;
                let Some((_, (file, span), _)) = self.db.running_call() else {
                    return Err(Why::Macro(message).into());
                };
                return self.fails(file, span, message);
            }
            _ => return Err(Stop::Failed),
        })
    }

    fn given_text(&mut self, text: &str) -> Given {
        let symbol = self.db.interner.intern(text);
        let id = self.db.text_data(symbol, false);
        Given::Two(Pointer::to(To::Data(id)), Meta::Len(text.len() as u64))
    }

    /// Ends the macro with `message`, which is shown at `span` of `file`.
    fn fails<T>(&mut self, file: FileId, span: Span, message: String) -> Run<T> {
        let kind = DiagnosticKind::Eval(EvalErrorKind { why: Why::Macro(message), within: None });
        self.db.late(Diagnostic { file, span, kind });
        Err(Stop::Failed)
    }

    /// The tokens that `given` is written as.
    fn literal(&mut self, given: Given, info: &Info) -> Run<u32> {
        let text = match &info.form {
            Form::Bool => (self.as_number(given, info)? != 0).to_string(),
            Form::Int { .. } if !matches!(self.db.types.kind(info.ty), TyKind::Type(_) | TyKind::Module) => {
                self.number_in(given, info)?.to_string()
            }
            Form::Char => format!("'\\u{{{:x}}}'", self.as_number(given, info)?),
            Form::Float => {
                let bits = self.as_number(given, info)?;
                let short = f32::from_bits(bits as u32);
                let number = if info.size == 4 { short.into() } else { f64::from_bits(bits) };
                if !number.is_finite() {
                    return Err(Why::NotPut(format!("{number}")).into());
                }
                if info.size == 4 { format!("{short:?}") } else { format!("{number:?}") }
            }
            Form::Wide(to) if self.db.types.kind(*to) == TyKind::Str => {
                let mut out = String::from('"');
                for c in self.text(given)?.chars() {
                    match c {
                        '"' | '\\' => out.extend(['\\', c]),
                        ' '..='~' => out.push(c),
                        _ => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
                    }
                }
                out.push('"');
                out
            }
            _ => return Err(Why::NotPut(self.db.show(info.ty)).into()),
        };
        let Some((at, ..)) = self.db.running_call() else { return Err(Stop::Failed) };
        Ok(self.db.made_list(&text, at))
    }

    /// The first token of `list` from the piece `from` on: what it is, its place, and the
    /// place after it, in 4, 30, and 30 bits. The one after a bracket is after what it opens.
    fn next_token(&mut self, list: u32, from: u32) -> u64 {
        let pieces = self.db.all_of(list);
        let mut rest = pieces.iter().enumerate().skip(from as usize);
        let found = rest.find_map(|(at, piece)| match piece {
            Piece::Token(token) => Some((at, token.kind)),
            _ => None,
        });
        let Some((at, kind)) = found else { return 0 };
        let mut end = at + 1;
        if kind_number(kind) == 5 {
            let mut depth = 1;
            for (index, piece) in rest {
                let Piece::Token(token) = piece else { continue };
                match token.kind {
                    tt!['('] | tt!['['] | tt!['{'] => depth += 1,
                    tt![')'] | tt![']'] | tt!['}'] => depth -= 1,
                    _ => {}
                }
                if depth == 0 {
                    end = index + 1;
                    break;
                }
            }
        }
        (kind_number(kind) << 60) | ((at as u64) << 30) | (end as u64)
    }
}

impl Db {
    fn stopped(&mut self, error: Diagnostic) -> Stop {
        self.late(error);
        Stop::Failed
    }

    /// Where something about the token of `list` at the piece `at` is shown. Past the end it
    /// is the last one.
    fn token_place(&mut self, list: u32, at: u32) -> (FileId, Span) {
        let pieces = self.all_of(list);
        let token = |piece: &Piece| match piece {
            Piece::Token(token) => Some(token.at),
            _ => None,
        };
        let next = pieces.iter().skip(at as usize).find_map(token);
        let found = next.or_else(|| {
            let last = pieces.iter().rev().find_map(token)?;
            let end = last.span.end;
            Some(Written { span: Span::new(end, end), ..last })
        });
        match (found, self.running_call()) {
            (Some(at), Some((_, call, _))) if at.mark != Mark::NONE => call,
            (Some(at), _) => (at.file, at.span),
            (None, Some((_, call, _))) => call,
            (None, None) => (FileId::FIRST, Span::default()),
        }
    }

    /// Reads what `core::macros` numbers `what` from the piece `at` of `list` on. Gives the
    /// list of it, or the number of the declaration, and the piece after it.
    fn read_part(&mut self, list: u32, at: u32, what: u32) -> Result<(u32, u32), Box<Diagnostic>> {
        let part = match what {
            0 => Part::Expr,
            1 => Part::Path,
            2 => Part::Pattern,
            _ => Part::Item,
        };
        let pieces = self.all_of(list);
        let mut built = self.take_built(list);
        let from = built.pieces.partition_point(|&piece| piece < at);
        let read = match part {
            Part::Item => self.given_item(&mut built, pieces.clone(), from).map(|(given, end)| {
                let What::Item(number) = given else { unreachable!("it is described as an item") };
                (number, end)
            }),
            _ => self.read(&mut built, from, part).map(|(end, _)| (0, end)),
        };
        let found = match read {
            Ok((number, end)) => {
                let next = if end == from { at } else { built.pieces[end - 1] + 1 };
                let number = match part {
                    Part::Item => number,
                    _ => {
                        let part = part_of(&pieces, built.pieces[from], next - 1);
                        self.list(part)
                    }
                };
                Ok((number, next))
            }
            Err(error) => {
                let token = built
                    .lexed
                    .tokens
                    .partition_point(|token| token.span.end <= error.span.start);
                let at = built.pieces.get(token).copied().unwrap_or(pieces.len() as u32);
                let (file, span) = self.token_place(list, at);
                let kind = DiagnosticKind::Parse(error.kind);
                Err(Diagnostic { file, span, kind }.into())
            }
        };
        self.keep_built(list, built);
        found
    }

    // ---------------------------------------------------------------------
    // Texts

    /// Where the bytes from `from` to `to` are of what the string literal `list` holds, and
    /// the literal.
    fn in_text(&mut self, list: u32, from: u32, to: u32) -> Option<(Token, Written)> {
        let pieces = self.all_of(list);
        let token = pieces.iter().find_map(|piece| match piece {
            Piece::Token(token) => Some(*token),
            _ => None,
        })?;
        let span = match token.text {
            None => {
                let start = token.at.span.start + 1;
                Span::new(start + from, (start + to).min(token.at.span.end))
            }
            // What it holds is written nowhere.
            Some(_) => token.at.span,
        };
        Some((token, Written { span, ..token.at }))
    }

    fn place_in_text(&mut self, list: u32, from: u32, to: u32) -> (FileId, Span) {
        match self.in_text(list, from, to) {
            Some((_, at)) if at.mark == Mark::NONE => (at.file, at.span),
            _ => self.token_place(list, 0),
        }
    }

    /// The expression that is written in the string literal `list` from the byte `from` to
    /// the byte `to`.
    fn code_in_text(&mut self, list: u32, from: u32, to: u32) -> Result<u32, Box<Diagnostic>> {
        let Some((token, _)) = self.in_text(list, from, to) else { return Ok(0) };
        let text = self.token_text(&token)[(from as usize + 1)..(to as usize + 1)].to_string();
        let lexed = tokenize(&text, &mut self.interner).unwrap_or_default();
        if let Some(error) = lexed.errors.first() {
            let (file, span) = self.place_in_text(list, from + error.span.start, from + error.span.end);
            return Err(Diagnostic { file, span, kind: DiagnosticKind::Lex(error.kind) }.into());
        }
        let mut pieces = Vec::with_capacity(lexed.tokens.len());
        let mut last = 0;
        for own in lexed.tokens.iter().filter(|own| own.kind != tt![eof]) {
            let Some((literal, at)) = self.in_text(list, from + own.span.start, from + own.span.end) else {
                break;
            };
            let gap = Gap::of(&text[last..(own.span.start as usize)]);
            last = own.span.end as usize;
            let text = literal.text.map(|_| self.interner.intern(own.span.text(&text)));
            pieces.push(Piece::Token(Token { kind: own.kind, text, at, gap }));
        }
        let code = self.list(pieces);
        let (part, next) = self.read_part(code, 0, 0)?;
        if (next as usize) < self.all_of(code).len() {
            let (file, span) = self.token_place(code, next);
            let message = "expected the end of the expression".to_string();
            let kind = DiagnosticKind::Eval(EvalErrorKind { why: Why::Macro(message), within: None });
            return Err(Diagnostic { file, span, kind }.into());
        }
        Ok(part)
    }

    /// A string literal of what is written in the string literal `list` from the byte `from`
    /// to the byte `to`.
    fn text_in_text(&mut self, list: u32, from: u32, to: u32) -> u32 {
        let Some((token, at)) = self.in_text(list, from, to) else { return 0 };
        let own = &self.token_text(&token)[(from as usize + 1)..(to as usize + 1)];
        let text = format!("\"{own}\"");
        self.made_list(&text, at)
    }

    /// `code`, about which errors are shown at the bytes from `from` to `to` of the string
    /// literal `list`.
    fn shown_in_text(&mut self, code: u32, list: u32, from: u32, to: u32) -> u32 {
        let (file, span) = self.place_in_text(list, from, to);
        self.list_shown(code, file, span)
    }
}
