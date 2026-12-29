//! Source text to tokens. The whole file is tokenized up front into a
//! `Vec<Token>` ending in exactly one `Eof`; each token is a kind and a byte
//! span. A literal's value is decoded in the same pass that checks it, so
//! its rules live here alone, and kept in `LexOutput::literals`. Doc comments
//! are kept apart, in `LexOutput::docs`, so the parser never steps over one.
//! Lexing never stops: an invalid character, literal or comment becomes an
//! `Error` token plus a `LexError`.

use thiserror::Error;

use super::{
    ast::{Lit, NumberType},
    span::Span,
    symbol::{Interner, Symbol},
    token::{Token, TokenKind, keyword},
};
use crate::tt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum LexErrorKind {
    #[error("unexpected character {0:?}")]
    UnexpectedChar(char),
    #[error("expected a builtin name after `@`")]
    ExpectedBuiltinName,
    #[error("unterminated string literal")]
    UnterminatedString,
    #[error("unterminated character literal")]
    UnterminatedChar,
    #[error("unterminated block comment")]
    UnterminatedBlockComment,
    #[error("empty character literal")]
    EmptyChar,
    #[error("character literal must contain exactly one character")]
    CharTooLong,
    #[error("a byte literal holds one ASCII character, and {0:?} is not one")]
    ByteNotAscii(char),
    #[error("invalid escape sequence")]
    InvalidEscape,
    #[error("`\\x` escapes take exactly two hex digits")]
    HexEscapeDigits,
    #[error("`\\x` escapes must be at most 0x7F")]
    HexEscapeOutOfRange,
    #[error("invalid unicode escape; expected `\\u{{...}}` with 1 to 6 hex digits")]
    InvalidUnicodeEscape,
    #[error("`\\u{{...}}` escapes must name a Unicode scalar value")]
    UnicodeEscapeNotScalar,
    #[error("invalid digit for a base-{base} literal")]
    InvalidDigit { base: u32 },
    #[error("base-{base} literal has no digits")]
    MissingDigits { base: u32 },
    #[error("expected digits after the exponent")]
    MissingExponentDigits,
    #[error("an origin name is `'` and an identifier that is not a keyword, or `'static`")]
    InvalidOriginName,
    #[error("integer literal is too large; the largest is 18446744073709551615")]
    IntTooLarge,
    #[error("float literal is too large for any float type")]
    FloatTooLarge,
    #[error("a C string cannot hold a zero byte, since one ends it")]
    ZeroInCString,
    /// A state the lexer believes cannot happen (see `diagnostics`).
    #[error("internal compiler error: {what}")]
    Internal { what: &'static str },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("{kind}")]
pub struct LexError {
    pub kind: LexErrorKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("source is {len} bytes; the maximum is {max} bytes", max = u32::MAX)]
pub struct SourceTooLarge {
    pub len: usize,
}

/// Token stream ending in exactly one `Eof` token, plus every diagnostic
/// produced along the way. Each diagnostic's span is covered by an `Error`
/// token, except errors inside otherwise well-formed trivia.
#[derive(Clone, Debug, Default)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    /// The doc comments, in source order.
    pub docs: Vec<DocComment>,
    /// The value of every number, string, and character token, in source
    /// order.
    pub literals: Vec<Literal>,
    pub errors: Vec<LexError>,
}

/// `/// text`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DocComment {
    pub span: Span,
    /// The index of the token after it.
    pub token: u32,
}

/// The value of a literal token, decoded as it is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Literal {
    /// Where its token starts.
    pub start: u32,
    pub lit: Lit,
    /// The type its suffix gives a number.
    pub suffix: Option<NumberType>,
}

pub fn tokenize(src: &str, interner: &mut Interner) -> Result<LexOutput, SourceTooLarge> {
    if src.len() > (u32::MAX as usize) {
        return Err(SourceTooLarge { len: src.len() });
    }
    let start = if src.starts_with('\u{FEFF}') { '\u{FEFF}'.len_utf8() } else { 0 };
    let mut lexer = Lexer::new(src, interner);
    lexer.pos = start;
    lexer.out.tokens.reserve((src.len() / 4) + 1);
    lexer.run();
    Ok(lexer.out)
}

/// `text` with its escapes resolved, by the rules of a string literal's
/// body, or `None` when it holds an invalid escape. For text taken from a
/// literal already lexed, such as the runs of a format string.
pub fn unescape(text: &str, interner: &mut Interner) -> Option<Symbol> {
    let mut lexer = Lexer::new(text, interner);
    while let Some(byte) = lexer.peek() {
        let c = if byte == b'\\' { lexer.lex_escape()? } else { lexer.bump_char()? };
        lexer.text.push(c);
    }
    Some(lexer.interner.intern(&lexer.text))
}

struct Lexer<'src> {
    src: &'src str,
    bytes: &'src [u8],
    pos: usize,
    /// The text of the literal being read, kept to be used again.
    text: String,
    interner: &'src mut Interner,
    out: LexOutput,
}

impl<'src> Lexer<'src> {
    fn new(src: &'src str, interner: &'src mut Interner) -> Self {
        Lexer {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            text: String::new(),
            interner,
            out: LexOutput::default(),
        }
    }

    fn run(&mut self) {
        loop {
            self.skip_trivia();
            let start = self.pos;
            match self.peek() {
                Some(byte) => {
                    let kind = self.lex_token(byte);
                    self.token(kind, start);
                }
                None => {
                    self.token(tt![eof], start);
                    break;
                }
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn consume(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    /// Advances past the character at `pos`, which is on a char boundary,
    /// and gives it; `None` at the end.
    fn bump_char(&mut self) -> Option<char> {
        let c = self.src[self.pos..].chars().next()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn token(&mut self, kind: TokenKind, start: usize) {
        self.out.tokens.push(Token { kind, span: span(start, self.pos) });
    }

    fn error(&mut self, kind: LexErrorKind, start: usize, end: usize) {
        self.out.errors.push(LexError { kind, span: span(start, end) });
    }

    /// Records the value of the literal token at `start`.
    fn literal(&mut self, start: usize, lit: Lit, suffix: Option<NumberType>) {
        let start = start as u32;
        self.out.literals.push(Literal { start, lit, suffix });
    }

    /// Exactly three slashes start a doc comment; four or more are a plain comment.
    fn at_doc_comment(&self) -> bool {
        (self.peek() == Some(b'/'))
            && (self.peek_at(1) == Some(b'/'))
            && (self.peek_at(2) == Some(b'/'))
            && (self.peek_at(3) != Some(b'/'))
    }

    fn skip_trivia(&mut self) {
        loop {
            match (self.peek(), self.peek_at(1)) {
                (Some(b' ' | b'\t' | b'\n' | b'\r'), _) => self.pos += 1,
                (Some(b'/'), Some(b'/')) => {
                    let doc = self.at_doc_comment();
                    let start = self.pos;
                    self.skip_line_comment();
                    if doc {
                        let token = self.out.tokens.len() as u32;
                        self.out.docs.push(DocComment { span: span(start, self.pos), token });
                    }
                }
                (Some(b'/'), Some(b'*')) => self.skip_block_comment(),
                _ => return,
            }
        }
    }

    fn skip_line_comment(&mut self) {
        while self.peek().is_some_and(|b| b != b'\n') {
            self.pos += 1;
        }
    }

    fn skip_block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        let mut depth: u32 = 1;
        while depth > 0 {
            match (self.peek(), self.peek_at(1)) {
                (None, _) => {
                    self.error(LexErrorKind::UnterminatedBlockComment, start, self.pos);
                    return;
                }
                (Some(b'/'), Some(b'*')) => {
                    depth += 1;
                    self.pos += 2;
                }
                (Some(b'*'), Some(b'/')) => {
                    depth -= 1;
                    self.pos += 2;
                }
                _ => self.pos += 1,
            }
        }
    }

    fn lex_token(&mut self, byte: u8) -> TokenKind {
        match byte {
            b'c' if self.peek_at(1) == Some(b'"') => {
                self.pos += 1;
                self.lex_string(self.pos - 1, true)
            }
            b'b' if self.peek_at(1) == Some(b'\'') => {
                self.pos += 1;
                self.lex_char(self.pos - 1, true)
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident(),
            b'0'..=b'9' => self.lex_number(),
            b'"' => self.lex_string(self.pos, false),
            b'\'' if self.at_origin() => self.lex_origin(),
            b'\'' => self.lex_char(self.pos, false),
            b'@' => self.lex_builtin(),
            b'$' => {
                self.pos += 1;
                tt![dollar]
            }
            0x80..=0xFF => self.lex_unexpected_char(),
            _ => self.lex_punct(byte),
        }
    }

    fn lex_ident(&mut self) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
        self.consume_ident_tail();
        let text = &self.src[start..self.pos];
        if text == "_" { tt![_] } else { keyword(text).unwrap_or(tt![ident]) }
    }

    fn consume_ident_tail(&mut self) {
        while matches!(self.peek(), Some(byte) if is_ident_continue(byte)) {
            self.pos += 1;
        }
    }

    /// `@` followed directly by an identifier-shaped name. Keyword-shaped
    /// names such as `@type` are builtin names too.
    fn lex_builtin(&mut self) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
        if matches!(self.peek(), Some(byte) if is_ident_start(byte)) {
            self.pos += 1;
            self.consume_ident_tail();
            tt![builtin]
        } else {
            self.error(LexErrorKind::ExpectedBuiltinName, start, self.pos);
            tt![error]
        }
    }

    /// Whether the `'` at the cursor starts an origin name: an identifier
    /// follows, and not a single character closed by another `'`, which is a
    /// character literal (spec 2.2.3).
    fn at_origin(&self) -> bool {
        matches!(self.peek_at(1), Some(byte) if is_ident_start(byte)) && (self.peek_at(2) != Some(b'\''))
    }

    /// `'` and an identifier. Two characters or more closed by another `'`,
    /// as in `'ab'`, are reported as the character literal they were meant to
    /// be, since nothing may follow an origin name with a `'` of its own.
    fn lex_origin(&mut self) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
        self.consume_ident_tail();
        if self.consume(b'\'') {
            self.error(LexErrorKind::CharTooLong, start, self.pos);
            return tt![error];
        }
        let name = &self.src[(start + 1)..self.pos];
        if (name == "_") || ((name != "static") && keyword(name).is_some()) {
            self.error(LexErrorKind::InvalidOriginName, start, self.pos);
            return tt![error];
        }
        tt![origin]
    }

    fn consume_decimal_digits(&mut self) {
        while matches!(self.peek(), Some(b'0'..=b'9' | b'_')) {
            self.pos += 1;
        }
    }

    /// True when the previous token is `.` or `?.` ending exactly at `start`,
    /// as in `t.0` or `t?.0`, so the digits are a tuple field index.
    fn follows_dot(&self, start: usize) -> bool {
        self.out
            .tokens
            .last()
            .is_some_and(|t| matches!(t.kind, tt![.] | tt![?.]) && ((t.span.end as usize) == start))
    }

    fn lex_number(&mut self) -> TokenKind {
        let start = self.pos;

        if self.peek() == Some(b'0') {
            match self.peek_at(1) {
                Some(b'b') => return self.lex_radix(start, 2),
                Some(b'o') => return self.lex_radix(start, 8),
                Some(b'x') => return self.lex_radix(start, 16),
                _ => {}
            }
        }

        let field_index = self.follows_dot(start);
        self.consume_decimal_digits();
        let mut kind = tt![int_lit];
        let digits_end = self.pos;

        if !field_index {
            if (self.peek() == Some(b'.')) && matches!(self.peek_at(1), Some(b'0'..=b'9')) {
                self.pos += 1;
                self.consume_decimal_digits();
                kind = tt![float_lit];
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                if !self.lex_exponent(start) {
                    return tt![error];
                }
                kind = tt![float_lit];
            }
        }

        let value_end = self.pos;
        let mut suffix = None;
        if matches!(self.peek(), Some(byte) if is_ident_continue(byte)) {
            self.consume_ident_tail();
            suffix = NumberType::parse(&self.src[value_end..self.pos]);
            let fits = suffix.is_some_and(|ty| ty.is_float() || (kind == tt![int_lit]));
            if !fits || field_index {
                return tt![suffixed];
            }
        }
        match kind {
            tt![int_lit] if suffix.is_none_or(|ty| !ty.is_float()) => {
                self.int_value(start, start, digits_end, 10, suffix)
            }
            _ => self.float_value(start, value_end, suffix),
        }
    }

    /// Records the value of the integer literal at `start`, whose digits in
    /// `base` lie between `from` and `to`, underscores among them. One
    /// past `u64::MAX` is reported (spec 2.3.1).
    fn int_value(&mut self, start: usize, from: usize, to: usize, base: u32, suffix: Option<NumberType>) -> TokenKind {
        let mut value: u64 = 0;
        for &byte in self.bytes[from..to].iter().filter(|&&b| b != b'_') {
            let Some(digit) = char::from(byte).to_digit(base) else {
                let what = "an integer literal the lexer accepted holds a digit outside its base";
                self.error(LexErrorKind::Internal { what }, start, self.pos);
                return tt![error];
            };
            match value
                .checked_mul(u64::from(base))
                .and_then(|v| v.checked_add(u64::from(digit)))
            {
                Some(next) => value = next,
                None => {
                    self.error(LexErrorKind::IntTooLarge, start, self.pos);
                    return tt![error];
                }
            }
        }
        self.literal(start, Lit::Int(value), suffix);
        tt![int_lit]
    }

    /// Records the value of the float literal from `start` to `end`, read to
    /// the nearest `f64`. One too large for `f64` fits no float type (spec
    /// 9.3.2), so it is reported.
    fn float_value(&mut self, start: usize, end: usize, suffix: Option<NumberType>) -> TokenKind {
        self.text.clear();
        self.text.extend(self.src[start..end].chars().filter(|&c| c != '_'));
        match self.text.parse::<f64>() {
            Ok(value) if value.is_finite() => {
                self.literal(start, Lit::float(value), suffix);
                tt![float_lit]
            }
            Ok(_) => {
                self.error(LexErrorKind::FloatTooLarge, start, self.pos);
                tt![error]
            }
            Err(_) => {
                let what = "a float literal the lexer accepted does not read as a number";
                self.error(LexErrorKind::Internal { what }, start, self.pos);
                tt![error]
            }
        }
    }

    /// Rust-style exponent: `e` or `E`, an optional sign, then digits and
    /// underscores containing at least one digit, as in `1e10`, `2.5E-3` or
    /// `1e_1_0`. Returns `false` after recording a diagnostic when no digit follows.
    fn lex_exponent(&mut self, start: usize) -> bool {
        self.pos += 1;
        if matches!(self.peek(), Some(b'+' | b'-')) {
            self.pos += 1;
        }
        let mut has_digit = false;
        while let Some(byte) = self.peek() {
            match byte {
                b'0'..=b'9' => has_digit = true,
                b'_' => {}
                _ => break,
            }
            self.pos += 1;
        }
        if !has_digit {
            self.consume_ident_tail();
            self.error(LexErrorKind::MissingExponentDigits, start, self.pos);
            return false;
        }
        true
    }

    fn lex_radix(&mut self, start: usize, base: u32) -> TokenKind {
        self.pos += 2;
        let mut digits: usize = 0;
        let mut invalid_at: Option<usize> = None;
        let mut suffix = None;
        let from = self.pos;
        let mut to = from;
        while let Some(byte) = self.peek() {
            if byte == b'_' {
                self.pos += 1;
                continue;
            }
            if !byte.is_ascii_alphanumeric() {
                break;
            }
            if char::from(byte).is_digit(base) {
                digits += 1;
            } else if invalid_at.is_none() {
                suffix = self.int_suffix();
                if suffix.is_some() {
                    self.consume_ident_tail();
                    break;
                }
                invalid_at = Some(self.pos);
            }
            self.pos += 1;
            to = self.pos;
        }
        if let Some(at) = invalid_at {
            self.error(LexErrorKind::InvalidDigit { base }, at, at + 1);
            return tt![error];
        }
        if digits == 0 {
            self.error(LexErrorKind::MissingDigits { base }, start, self.pos);
            return tt![error];
        }
        self.int_value(start, from, to, base, suffix)
    }

    /// The integer type the identifier characters at the cursor name.
    fn int_suffix(&self) -> Option<NumberType> {
        let rest = &self.bytes[self.pos..];
        let len = rest.iter().take_while(|&&byte| is_ident_continue(byte)).count();
        NumberType::parse(&self.src[self.pos..(self.pos + len)]).filter(|ty| !ty.is_float())
    }

    /// A string literal, from its opening quote at the cursor, whose token
    /// starts at `start`. A C string's `c` comes before the quote.
    fn lex_string(&mut self, start: usize, is_c: bool) -> TokenKind {
        self.pos += 1;
        self.text.clear();
        let mut ok = true;
        loop {
            match self.peek() {
                None => {
                    self.error(LexErrorKind::UnterminatedString, start, self.pos);
                    return tt![error];
                }
                Some(b'"') => {
                    self.pos += 1;
                    break;
                }
                Some(b'\\') => match self.lex_escape() {
                    Some(c) => self.text.push(c),
                    None => ok = false,
                },
                Some(_) => {
                    let c = self.bump_char();
                    self.text.extend(c);
                }
            }
        }
        if !ok {
            return tt![error];
        }
        let value = self.interner.intern(&self.text);
        if !is_c {
            self.literal(start, Lit::Str(value), None);
            return tt![str_lit];
        }
        if self.text.contains('\0') {
            self.error(LexErrorKind::ZeroInCString, start, self.pos);
            return tt![error];
        }
        self.literal(start, Lit::CStr(value), None);
        tt![c_str_lit]
    }

    /// A character literal, from its opening quote at the cursor, whose token
    /// starts at `start`. A byte literal's `b` comes before the quote, and it
    /// is the integer literal that its value and the suffix `u8` make.
    fn lex_char(&mut self, start: usize, is_byte: bool) -> TokenKind {
        self.pos += 1;
        let mut ok = true;
        let mut value = None;
        let mut count: u32 = 0;
        loop {
            match self.peek() {
                None | Some(b'\n') => {
                    self.error(LexErrorKind::UnterminatedChar, start, self.pos);
                    return tt![error];
                }
                Some(b'\'') => {
                    self.pos += 1;
                    break;
                }
                Some(b'\\') => {
                    match self.lex_escape() {
                        Some(c) => value = Some(c),
                        None => ok = false,
                    }
                    count += 1;
                }
                Some(_) => {
                    value = self.bump_char();
                    count += 1;
                }
            }
        }
        if count == 0 {
            self.error(LexErrorKind::EmptyChar, start, self.pos);
            return tt![error];
        }
        if count > 1 {
            self.error(LexErrorKind::CharTooLong, start, self.pos);
            return tt![error];
        }
        let Some(c) = value.filter(|_| ok) else {
            return tt![error];
        };
        if !is_byte {
            self.literal(start, Lit::Char(c), None);
            return tt![char_lit];
        }
        if !c.is_ascii() {
            self.error(LexErrorKind::ByteNotAscii(c), start, self.pos);
            return tt![error];
        }
        let suffix = NumberType::Int { signed: false, bits: 8 };
        self.literal(start, Lit::Int(u64::from(c)), Some(suffix));
        tt![int_lit]
    }

    /// Reads one escape sequence starting at `\` and gives the character it
    /// stands for, or `None` if it is invalid; the diagnostic is already
    /// recorded unless input ended, in which case the enclosing literal
    /// reports itself as unterminated.
    fn lex_escape(&mut self) -> Option<char> {
        let start = self.pos;
        self.pos += 1;
        let simple = match self.peek()? {
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'0' => '\0',
            b'\\' => '\\',
            b'\'' => '\'',
            b'"' => '"',
            b'x' => {
                self.pos += 1;
                return self.lex_hex_escape(start);
            }
            b'u' => {
                self.pos += 1;
                return self.lex_unicode_escape(start);
            }
            _ => {
                self.bump_char();
                self.error(LexErrorKind::InvalidEscape, start, self.pos);
                return None;
            }
        };
        self.pos += 1;
        Some(simple)
    }

    /// `\xHH` with exactly two hex digits and a value of at most 0x7F.
    fn lex_hex_escape(&mut self, start: usize) -> Option<char> {
        let mut value: u32 = 0;
        for _ in 0..2 {
            match self.peek().and_then(|byte| char::from(byte).to_digit(16)) {
                Some(digit) => {
                    value = (value * 16) + digit;
                    self.pos += 1;
                }
                _ => {
                    self.error(LexErrorKind::HexEscapeDigits, start, self.pos);
                    return None;
                }
            }
        }
        if value > 0x7F {
            self.error(LexErrorKind::HexEscapeOutOfRange, start, self.pos);
            return None;
        }
        char::from_u32(value)
    }

    /// `\u{H...}` with 1 to 6 hex digits naming a Unicode scalar value.
    fn lex_unicode_escape(&mut self, start: usize) -> Option<char> {
        if !self.consume(b'{') {
            self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
            return None;
        }
        let mut value: u32 = 0;
        let mut digits: u32 = 0;
        loop {
            match self.peek() {
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                Some(byte) if let Some(digit) = char::from(byte).to_digit(16) => {
                    if digits < 6 {
                        value = (value * 16) + digit;
                    }
                    digits += 1;
                    self.pos += 1;
                }
                _ => {
                    self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
                    return None;
                }
            }
        }
        if (digits == 0) || (digits > 6) {
            self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
            return None;
        }
        let value = char::from_u32(value);
        if value.is_none() {
            self.error(LexErrorKind::UnicodeEscapeNotScalar, start, self.pos);
        }
        value
    }

    fn lex_unexpected_char(&mut self) -> TokenKind {
        let start = self.pos;
        if let Some(c) = self.src[start..].chars().next() {
            self.pos += c.len_utf8();
            self.error(LexErrorKind::UnexpectedChar(c), start, self.pos);
        } else {
            self.pos = self.bytes.len();
        }
        tt![error]
    }

    fn with_eq(&mut self, plain: TokenKind, compound: TokenKind) -> TokenKind {
        if self.consume(b'=') { compound } else { plain }
    }

    fn lex_punct(&mut self, byte: u8) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
        match byte {
            b'(' => tt!['('],
            b')' => tt![')'],
            b'[' => tt!['['],
            b']' => tt![']'],
            b'{' => tt!['{'],
            b'}' => tt!['}'],
            b',' => tt![,],
            b';' => tt![;],
            b'~' => tt![~],
            b'#' => tt![#],
            b'?' => {
                // `?.` is optional mapping; `?..` stays `?` then `..`.
                if (self.peek() == Some(b'.')) && (self.peek_at(1) != Some(b'.')) {
                    self.pos += 1;
                    tt![?.]
                } else {
                    tt![?]
                }
            }
            b':' => {
                if self.consume(b':') {
                    tt![::]
                } else if self.consume(b'=') {
                    tt![:=]
                } else {
                    tt![:]
                }
            }
            b'.' => {
                if self.consume(b'.') {
                    if self.consume(b'.') {
                        tt![...]
                    } else if self.consume(b'+') {
                        self.with_eq(tt![..+], tt![..+=])
                    } else {
                        self.with_eq(tt![..], tt![..=])
                    }
                } else {
                    tt![.]
                }
            }
            b'=' => {
                if self.consume(b'=') {
                    tt![==]
                } else if self.consume(b'>') {
                    tt![=>]
                } else {
                    tt![=]
                }
            }
            // `!=` is read greedily, so `opt!=x` is a comparison.
            b'!' => self.with_eq(tt![!], tt![!=]),
            b'<' => {
                if self.consume(b'<') {
                    if self.consume(b'|') { self.with_eq(tt![<<|], tt![<<|=]) } else { self.with_eq(tt![<<], tt![<<=]) }
                } else {
                    self.with_eq(tt![<], tt![<=])
                }
            }
            b'>' => {
                if self.consume(b'>') {
                    self.with_eq(tt![>>], tt![>>=])
                } else {
                    self.with_eq(tt![>], tt![>=])
                }
            }
            b'-' => {
                if self.consume(b'>') {
                    tt![->]
                } else if self.consume(b'%') {
                    self.with_eq(tt![-%], tt![-%=])
                } else if self.consume(b'|') {
                    self.with_eq(tt![-|], tt![-|=])
                } else {
                    self.with_eq(tt![-], tt![-=])
                }
            }
            // There is no `++=`, so `a ++= b` lexes as `++` then `=`.
            b'+' => {
                if self.consume(b'+') {
                    tt![++]
                } else if self.consume(b'%') {
                    self.with_eq(tt![+%], tt![+%=])
                } else if self.consume(b'|') {
                    self.with_eq(tt![+|], tt![+|=])
                } else {
                    self.with_eq(tt![+], tt![+=])
                }
            }
            b'*' => {
                if self.consume(b'%') {
                    self.with_eq(tt![*%], tt![*%=])
                } else if self.consume(b'|') {
                    self.with_eq(tt![*|], tt![*|=])
                } else if self.consume(b'*') {
                    tt![**]
                } else {
                    self.with_eq(tt![*], tt![*=])
                }
            }
            b'/' => self.with_eq(tt![/], tt![/=]),
            b'%' => self.with_eq(tt![%], tt![%=]),
            // `&&` and `||` are single tokens so the parser can report them
            // between operands; in an operand, `&&` is two `&` and `||` an
            // empty closure parameter list.
            b'&' => {
                if self.consume(b'&') {
                    tt![&&]
                } else {
                    self.with_eq(tt![&], tt![&=])
                }
            }
            b'|' => {
                if self.consume(b'|') {
                    tt![||]
                } else {
                    self.with_eq(tt![|], tt![|=])
                }
            }
            b'^' => self.with_eq(tt![^], tt![^=]),
            other => {
                self.error(LexErrorKind::UnexpectedChar(char::from(other)), start, self.pos);
                tt![error]
            }
        }
    }
}

fn span(start: usize, end: usize) -> Span {
    Span::new(start as u32, end as u32)
}

fn is_ident_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || (byte == b'_')
}

fn is_ident_continue(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || (byte == b'_')
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lex(src: &str) -> LexOutput {
        tokenize(src, &mut Interner::new()).expect("test sources are small")
    }

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(src).tokens.iter().map(|token| token.kind).collect()
    }

    fn error_kinds(src: &str) -> Vec<LexErrorKind> {
        lex(src).errors.iter().map(|error| error.kind).collect()
    }

    fn texts(src: &str) -> Vec<&str> {
        lex(src).tokens.iter().map(|token| token.span.text(src)).collect()
    }

    /// Asserts that `src` lexes without diagnostics into `expected` followed by `Eof`.
    fn assert_lexes(src: &str, expected: &[TokenKind]) {
        let output = lex(src);
        assert!(
            output.errors.is_empty(),
            "unexpected errors in {src:?}: {:?}",
            output.errors
        );
        let mut want = expected.to_vec();
        want.push(tt![eof]);
        let got: Vec<TokenKind> = output.tokens.iter().map(|token| token.kind).collect();
        assert_eq!(got, want, "source: {src:?}");
    }

    #[test]
    fn empty_source_is_just_eof() {
        assert_lexes("", &[]);
        assert_lexes("  \n\t\r\n // only a comment", &[]);
        let output = lex("   ");
        assert_eq!(output.tokens[0].span, Span::new(3, 3));
    }

    #[test]
    fn every_keyword() {
        assert_lexes(
            "fn const mut struct union enum trait impl type is comptime where \
             if else match while for in loop break continue return as and or not \
             true false Self pub use mod unsafe static try catch defer errdefer \
             move extern asm own",
            &[
                tt![fn],
                tt![const],
                tt![mut],
                tt![struct],
                tt![union],
                tt![enum],
                tt![trait],
                tt![impl],
                tt![type],
                tt![is],
                tt![comptime],
                tt![where],
                tt![if],
                tt![else],
                tt![match],
                tt![while],
                tt![for],
                tt![in],
                tt![loop],
                tt![break],
                tt![continue],
                tt![return],
                tt![as],
                tt![and],
                tt![or],
                tt![not],
                tt![true],
                tt![false],
                tt![Self],
                tt![pub],
                tt![use],
                tt![mod],
                tt![unsafe],
                tt![static],
                tt![try],
                tt![catch],
                tt![defer],
                tt![errdefer],
                tt![move],
                tt![extern],
                tt![asm],
                tt![own],
            ],
        );
    }

    #[test]
    fn identifiers() {
        assert_lexes(
            "foo _ _bar __ x1 self rawness statics any int void never Vec2 trying catcher",
            &[
                tt![ident],
                tt![_],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
                tt![ident],
            ],
        );
    }

    #[test]
    fn every_operator_and_punctuation() {
        assert_lexes(
            "( ) [ ] { } , ; : :: . .. ..= ..+ ..+= -> => ? ?. ! # _ = == != < <= > >= \
             + ++ - * / % & | ^ ~ << >> += -= *= /= %= &= |= ^= <<= >>=",
            &[
                tt!['('],
                tt![')'],
                tt!['['],
                tt![']'],
                tt!['{'],
                tt!['}'],
                tt![,],
                tt![;],
                tt![:],
                tt![::],
                tt![.],
                tt![..],
                tt![..=],
                tt![..+],
                tt![..+=],
                tt![->],
                tt![=>],
                tt![?],
                tt![?.],
                tt![!],
                tt![#],
                tt![_],
                tt![=],
                tt![==],
                tt![!=],
                tt![<],
                tt![<=],
                tt![>],
                tt![>=],
                tt![+],
                tt![++],
                tt![-],
                tt![*],
                tt![/],
                tt![%],
                tt![&],
                tt![|],
                tt![^],
                tt![~],
                tt![<<],
                tt![>>],
                tt![+=],
                tt![-=],
                tt![*=],
                tt![/=],
                tt![%=],
                tt![&=],
                tt![|=],
                tt![^=],
                tt![<<=],
                tt![>>=],
            ],
        );
    }

    #[test]
    fn maximal_munch_without_spaces() {
        assert_lexes(
            "a::b..=c->d=>e<<=f>>=g",
            &[
                tt![ident],
                tt![::],
                tt![ident],
                tt![..=],
                tt![ident],
                tt![->],
                tt![ident],
                tt![=>],
                tt![ident],
                tt![<<=],
                tt![ident],
                tt![>>=],
                tt![ident],
            ],
        );
    }

    #[test]
    fn concatenation() {
        assert_lexes("a ++ b", &[tt![ident], tt![++], tt![ident]]);
        assert_lexes("a++b", &[tt![ident], tt![++], tt![ident]]);
        assert_lexes("a+++b", &[tt![ident], tt![++], tt![+], tt![ident]]);
        assert_lexes("a++=b", &[tt![ident], tt![++], tt![=], tt![ident]]);
        assert_lexes("a+=b", &[tt![ident], tt![+=], tt![ident]]);
        assert_lexes(
            "header ++ payload ++ [0; 2]",
            &[
                tt![ident],
                tt![++],
                tt![ident],
                tt![++],
                tt!['['],
                tt![int_lit],
                tt![;],
                tt![int_lit],
                tt![']'],
            ],
        );
    }

    #[test]
    fn bangs() {
        assert_lexes("opt!", &[tt![ident], tt![!]]);
        assert_lexes("opt!.field", &[tt![ident], tt![!], tt![.], tt![ident]]);
        assert_lexes("opt! == x", &[tt![ident], tt![!], tt![==], tt![ident]]);
        assert_lexes("opt!=x", &[tt![ident], tt![!=], tt![ident]]);
        assert_lexes("f()!", &[tt![ident], tt!['('], tt![')'], tt![!]]);
        assert_lexes(
            "v! => consume(v)",
            &[tt![ident], tt![!], tt![=>], tt![ident], tt!['('], tt![ident], tt![')']],
        );
        assert_lexes(
            "while mut item! := queue.pop()",
            &[
                tt![while],
                tt![mut],
                tt![ident],
                tt![!],
                tt![:=],
                tt![ident],
                tt![.],
                tt![ident],
                tt!['('],
                tt![')'],
            ],
        );
    }

    #[test]
    fn optional_mapping_and_prefix_question() {
        assert_lexes("a?.b", &[tt![ident], tt![?.], tt![ident]]);
        assert_lexes("opt?.method()", &[tt![ident], tt![?.], tt![ident], tt!['('], tt![')']]);
        assert_lexes("?T", &[tt![?], tt![ident]]);
        assert_lexes("?*T", &[tt![?], tt![*], tt![ident]]);
        assert_lexes("*?T", &[tt![*], tt![?], tt![ident]]);
        assert_lexes("?..", &[tt![?], tt![..]]);
        assert_lexes("? .", &[tt![?], tt![.]]);
    }

    #[test]
    fn tuple_field_indices() {
        assert_lexes("t.0.1", &[tt![ident], tt![.], tt![int_lit], tt![.], tt![int_lit]]);
        assert_lexes("t?.0", &[tt![ident], tt![?.], tt![int_lit]]);
        assert_lexes("t.0.field", &[tt![ident], tt![.], tt![int_lit], tt![.], tt![ident]]);
    }

    #[test]
    fn builtins() {
        let src = "@alloc(Vec2 { x: 0.0 }) @take(x) @type";
        assert_lexes(
            src,
            &[
                tt![builtin],
                tt!['('],
                tt![ident],
                tt!['{'],
                tt![ident],
                tt![:],
                tt![float_lit],
                tt!['}'],
                tt![')'],
                tt![builtin],
                tt!['('],
                tt![ident],
                tt![')'],
                tt![builtin],
            ],
        );
        let output = lex(src);
        assert_eq!(output.tokens[0].span.text(src), "@alloc");
    }

    #[test]
    fn builtin_errors() {
        assert_eq!(kinds("@ alloc"), vec![tt![error], tt![ident], tt![eof]]);
        assert_eq!(error_kinds("@ alloc"), vec![LexErrorKind::ExpectedBuiltinName]);
        assert_eq!(kinds("@1"), vec![tt![error], tt![int_lit], tt![eof]]);
        assert_eq!(kinds("@"), vec![tt![error], tt![eof]]);
        assert_eq!(lex("@ x").errors[0].span, Span::new(0, 1));
    }

    #[test]
    fn attributes() {
        assert_lexes(
            "#[intrinsic(vec_push)] fn push();",
            &[
                tt![#],
                tt!['['],
                tt![ident],
                tt!['('],
                tt![ident],
                tt![')'],
                tt![']'],
                tt![fn],
                tt![ident],
                tt!['('],
                tt![')'],
                tt![;],
            ],
        );
    }

    #[test]
    fn labels() {
        assert_lexes(
            "outer: for row in rows { continue :outer; break :outer cell; }",
            &[
                tt![ident],
                tt![:],
                tt![for],
                tt![ident],
                tt![in],
                tt![ident],
                tt!['{'],
                tt![continue],
                tt![:],
                tt![ident],
                tt![;],
                tt![break],
                tt![:],
                tt![ident],
                tt![ident],
                tt![;],
                tt!['}'],
            ],
        );
    }

    #[test]
    fn closures() {
        assert_lexes(
            "|x: f32| x * scale",
            &[
                tt![|],
                tt![ident],
                tt![:],
                tt![ident],
                tt![|],
                tt![ident],
                tt![*],
                tt![ident],
            ],
        );
        assert_lexes("|| 0", &[tt![||], tt![int_lit]]);
        assert_lexes("| | 0", &[tt![|], tt![|], tt![int_lit]]);
        assert_lexes(
            "|a: int|: int { a }",
            &[
                tt![|],
                tt![ident],
                tt![:],
                tt![ident],
                tt![|],
                tt![:],
                tt![ident],
                tt!['{'],
                tt![ident],
                tt!['}'],
            ],
        );
    }

    #[test]
    fn references_and_pointers() {
        assert_lexes("&&T", &[tt![&&], tt![ident]]);
        assert_lexes("& &T", &[tt![&], tt![&], tt![ident]]);
        assert_lexes("&mut [T]", &[tt![&], tt![mut], tt!['['], tt![ident], tt![']']]);
        assert_lexes("*mut u8", &[tt![*], tt![mut], tt![ident]]);
        assert_lexes("&any(Draw)", &[tt![&], tt![ident], tt!['('], tt![ident], tt![')']]);
        assert_lexes("?&mut T", &[tt![?], tt![&], tt![mut], tt![ident]]);
    }

    #[test]
    fn errors_and_unsafe() {
        assert_lexes(
            "bytes := try load(path);",
            &[
                tt![ident],
                tt![:=],
                tt![try],
                tt![ident],
                tt!['('],
                tt![ident],
                tt![')'],
                tt![;],
            ],
        );
        assert_lexes(
            "load(path) catch |e| fallback(e)",
            &[
                tt![ident],
                tt!['('],
                tt![ident],
                tt![')'],
                tt![catch],
                tt![|],
                tt![ident],
                tt![|],
                tt![ident],
                tt!['('],
                tt![ident],
                tt![')'],
            ],
        );
        assert_lexes(
            "unsafe { p: *mut u8 = q; }",
            &[
                tt![unsafe],
                tt!['{'],
                tt![ident],
                tt![:],
                tt![*],
                tt![mut],
                tt![ident],
                tt![=],
                tt![ident],
                tt![;],
                tt!['}'],
            ],
        );
    }

    #[test]
    fn inferred_literals() {
        assert_lexes(
            ".{ x: 1, .. } .Red",
            &[
                tt![.],
                tt!['{'],
                tt![ident],
                tt![:],
                tt![int_lit],
                tt![,],
                tt![..],
                tt!['}'],
                tt![.],
                tt![ident],
            ],
        );
    }

    #[test]
    fn numbers() {
        assert_lexes(
            "42 1_000 0xFF 0b1010 0o17 1.5 2.0e10 1_000.25 1e10 2.5e-3 0x_FF",
            &[
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![int_lit],
            ],
        );
        assert_lexes("1..2", &[tt![int_lit], tt![..], tt![int_lit]]);
        assert_lexes("1..=2", &[tt![int_lit], tt![..=], tt![int_lit]]);
        assert_lexes("1..+2", &[tt![int_lit], tt![..+], tt![int_lit]]);
        assert_lexes("1..+=2", &[tt![int_lit], tt![..+=], tt![int_lit]]);
        assert_lexes("1.0..2.0", &[tt![float_lit], tt![..], tt![float_lit]]);
        assert_lexes(
            "1.max(2)",
            &[tt![int_lit], tt![.], tt![ident], tt!['('], tt![int_lit], tt![')']],
        );
        assert_lexes("-1", &[tt![-], tt![int_lit]]);
    }

    #[test]
    fn exponents() {
        assert_lexes(
            "1e10 1E10 1e+10 1e-10 2.5E-3 1_000e1_0 1e_10 1e+_5 7e0",
            &[
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
            ],
        );
        let src = "1e10.max(x) 2e3..4e3";
        assert_lexes(
            src,
            &[
                tt![float_lit],
                tt![.],
                tt![ident],
                tt!['('],
                tt![ident],
                tt![')'],
                tt![float_lit],
                tt![..],
                tt![float_lit],
            ],
        );
        assert_eq!(texts(src)[0], "1e10");
        assert_eq!(texts(src)[6], "2e3");
        assert_lexes("0x1e5", &[tt![int_lit]]);
        assert_lexes("2.e10", &[tt![int_lit], tt![.], tt![ident]]);
    }

    #[test]
    fn exponent_errors() {
        for src in ["1e", "1e+", "1e-", "1e_", "1e+_", "2.5e", "1ex", "1e+x"] {
            assert_eq!(error_kinds(src), vec![LexErrorKind::MissingExponentDigits], "{src}");
            assert_eq!(kinds(src), vec![tt![error], tt![eof]], "{src}");
        }
        assert_lexes("1e5x 1.5e3f32", &[tt![suffixed], tt![float_lit]]);
        assert_eq!(lex("1e+ y").errors[0].span, Span::new(0, 3));
    }

    #[test]
    fn number_errors() {
        assert_eq!(error_kinds("0x"), vec![LexErrorKind::MissingDigits { base: 16 }]);
        assert_eq!(error_kinds("0b102"), vec![LexErrorKind::InvalidDigit { base: 2 }]);
        assert_eq!(error_kinds("0o8"), vec![LexErrorKind::InvalidDigit { base: 8 }]);
        assert_lexes("12px 1.5i32 1u65 1u08 2f16 t.0u8", &{
            let suffixed = tt![suffixed];
            [
                suffixed,
                suffixed,
                suffixed,
                suffixed,
                suffixed,
                tt![ident],
                tt![.],
                suffixed,
            ]
        });
        assert_eq!(lex("0b102").errors[0].span, Span::new(4, 5));
        assert_eq!(error_kinds("18446744073709551616"), vec![LexErrorKind::IntTooLarge]);
        assert_eq!(error_kinds("0x1_0000_0000_0000_0000"), vec![LexErrorKind::IntTooLarge]);
        assert_eq!(error_kinds("1e309 1.8e308"), vec![LexErrorKind::FloatTooLarge; 2]);
        assert_eq!(kinds("1e400"), vec![tt![error], tt![eof]]);
    }

    /// The value of the one literal `src` is, and its suffix, with a string
    /// shown as its text.
    fn value(src: &str) -> String {
        let mut interner = Interner::new();
        let out = tokenize(src, &mut interner).expect("test sources are small");
        assert!(out.errors.is_empty(), "{src}: {:?}", out.errors);
        assert_eq!(out.tokens.len(), 2, "{src}");
        let Literal { start, lit, suffix } = out.literals[0];
        assert_eq!(start, 0);
        let lit = match lit {
            Lit::Int(value) => value.to_string(),
            Lit::Float(_) => format!("{:?}", lit.float_value().expect("a float")),
            Lit::Str(text) | Lit::CStr(text) => interner.resolve(text).to_string(),
            Lit::Char(c) => c.to_string(),
            Lit::Bool(_) => unreachable!("the parser reads these"),
        };
        suffix.map_or(lit.clone(), |ty| format!("{lit} {ty}"))
    }

    #[test]
    fn literal_values() {
        assert_eq!(value("18446744073709551615"), u64::MAX.to_string());
        assert_eq!(value("0xFF_FF"), "65535");
        assert_eq!(value("0b1010"), "10");
        assert_eq!(value("1_000.25"), "1000.25");
        assert_eq!(value("1e_1_0"), "10000000000.0");
        assert_eq!(value(r#""a\n\x41\u{1F600}é""#), "a\nA😀é");
        assert_eq!(value(r"'\''"), "'");
        assert_eq!(value("'€'"), "€");
        let mut interner = Interner::new();
        let text = unescape(r"a\tb\u{41}", &mut interner).expect("valid escapes");
        assert_eq!(interner.resolve(text), "a\tbA");
        assert_eq!(unescape(r"\q", &mut interner), None);
    }

    // rule: 2.3.11
    #[test]
    fn c_strings() {
        assert_lexes(
            r#"c"main" c "x" abc"#,
            &[tt![c_str_lit], tt![ident], tt![str_lit], tt![ident]],
        );
        assert_eq!(texts(r#"c"main""#)[0], r#"c"main""#);
        assert_eq!(value(r#"c"a\x41""#), "aA");
        assert_eq!(error_kinds(r#"c"a\0b""#), [LexErrorKind::ZeroInCString]);
        assert_eq!(error_kinds(r#"c"open"#), [LexErrorKind::UnterminatedString]);
    }

    #[test]
    fn strings() {
        let src = r#""a\n\r\t\0\\\'\"\u{1F600}\x41\x7F é""#;
        assert_lexes(src, &[tt![str_lit]]);
        assert_eq!(error_kinds(r#""bad\q""#), vec![LexErrorKind::InvalidEscape]);
        assert_eq!(error_kinds(r#""\x4""#), vec![LexErrorKind::HexEscapeDigits]);
        assert_eq!(error_kinds(r#""\x80""#), vec![LexErrorKind::HexEscapeOutOfRange]);
        assert_eq!(
            error_kinds(r#""\u{110000}""#),
            vec![LexErrorKind::UnicodeEscapeNotScalar]
        );
        assert_eq!(error_kinds(r#""\u{D800}""#), vec![LexErrorKind::UnicodeEscapeNotScalar]);
        assert_eq!(error_kinds(r#""\u{}""#), vec![LexErrorKind::InvalidUnicodeEscape]);
        assert_eq!(
            error_kinds(r#""\u{1234567}""#),
            vec![LexErrorKind::InvalidUnicodeEscape]
        );
        assert_eq!(error_kinds(r#""\u41""#), vec![LexErrorKind::InvalidUnicodeEscape]);
        assert_eq!(error_kinds("\"open"), vec![LexErrorKind::UnterminatedString]);
        assert_eq!(error_kinds("\"open\\"), vec![LexErrorKind::UnterminatedString]);
        assert_eq!(kinds("\"open"), vec![tt![error], tt![eof]]);
        assert_eq!(kinds(r#""bad\q" x"#), vec![tt![error], tt![ident], tt![eof]]);
    }

    #[test]
    fn chars() {
        assert_eq!(
            kinds(r"'a' '\n' '' 'ab' 'é' '\u{1F600}'"),
            vec![
                tt![char_lit],
                tt![char_lit],
                tt![error],
                tt![error],
                tt![char_lit],
                tt![char_lit],
                tt![eof]
            ]
        );
        assert_eq!(
            error_kinds(r"'a' '\n' '' 'ab' 'é' '\u{1F600}'"),
            vec![LexErrorKind::EmptyChar, LexErrorKind::CharTooLong]
        );
        assert_eq!(error_kinds("'é\nb"), vec![LexErrorKind::UnterminatedChar]);
        assert_eq!(error_kinds(r"'\q'"), vec![LexErrorKind::InvalidEscape]);
    }

    // rule: 2.3.12
    #[test]
    fn bytes() {
        assert_lexes(
            r"b'a' b 'a' b'\'' ab'a'",
            &[
                tt![int_lit],
                tt![ident],
                tt![char_lit],
                tt![int_lit],
                tt![ident],
                tt![char_lit],
            ],
        );
        assert_eq!(texts(r"b'\n'")[0], r"b'\n'");
        assert_eq!(value("b'a'"), "97 u8");
        assert_eq!(value(r"b'\0'"), "0 u8");
        assert_eq!(value(r"b'\x7F'"), "127 u8");
        assert_eq!(value(r"b'\u{41}'"), "65 u8");
        assert_eq!(error_kinds("b'é'"), [LexErrorKind::ByteNotAscii('é')]);
        assert_eq!(error_kinds(r"b'\u{80}'"), [LexErrorKind::ByteNotAscii('\u{80}')]);
        assert_eq!(error_kinds(r"b'\x80'"), [LexErrorKind::HexEscapeOutOfRange]);
        assert_eq!(
            error_kinds("b'' b'ab'"),
            [LexErrorKind::EmptyChar, LexErrorKind::CharTooLong]
        );
        assert_eq!(error_kinds("b'a"), [LexErrorKind::UnterminatedChar]);
        assert_eq!(kinds("b'ab' x"), [tt![error], tt![ident], tt![eof]]);
    }

    #[test]
    fn comments() {
        assert_lexes(
            "a /* x /* y */ z */ b // c\n/// doc\n//// plain\nd",
            &[tt![ident], tt![ident], tt![ident]],
        );
        assert_eq!(
            error_kinds("a /* never closed"),
            vec![LexErrorKind::UnterminatedBlockComment]
        );
        assert_eq!(
            error_kinds("a /* outer /* inner */"),
            vec![LexErrorKind::UnterminatedBlockComment]
        );
        let src = "a /// One.\n/// Two.\nfn x() {} ///";
        let docs: Vec<(&str, u32)> = lex(src)
            .docs
            .iter()
            .map(|doc| (doc.span.text(src), doc.token))
            .collect();
        assert_eq!(docs, [("/// One.", 1), ("/// Two.", 1), ("///", 7)]);
        assert_lexes("a / b /= c", &[tt![ident], tt![/], tt![ident], tt![/=], tt![ident]]);
    }

    #[test]
    fn unexpected_characters() {
        assert_eq!(
            kinds("a ° é ` \\"),
            vec![tt![ident], tt![error], tt![error], tt![error], tt![error], tt![eof]]
        );
        assert_eq!(
            error_kinds("a ° é ` \\"),
            vec![
                LexErrorKind::UnexpectedChar('°'),
                LexErrorKind::UnexpectedChar('é'),
                LexErrorKind::UnexpectedChar('`'),
                LexErrorKind::UnexpectedChar('\\'),
            ]
        );
        assert_eq!(lex("é").errors[0].span, Span::new(0, 2));
    }

    #[test]
    fn spans_cover_source_text() {
        let src = "x := 0xFF ++ @alloc(y)!;";
        assert_eq!(
            texts(src),
            vec!["x", ":=", "0xFF", "++", "@alloc", "(", "y", ")", "!", ";", ""]
        );
    }

    #[test]
    fn leading_bom_is_skipped() {
        assert_lexes("\u{FEFF}fn", &[tt![fn]]);
    }

    // rule: 2.2.3
    #[test]
    fn origin_names() {
        assert_lexes(
            "&'o T 'static 'a: 'b 'a' '_' 'x",
            &[
                tt![&],
                tt![origin],
                tt![ident],
                tt![origin],
                tt![origin],
                tt![:],
                tt![origin],
                tt![char_lit],
                tt![char_lit],
                tt![origin],
            ],
        );
        assert_eq!(texts("&'node T")[1], "'node");
        assert_eq!(error_kinds("'_ 'fn"), vec![LexErrorKind::InvalidOriginName; 2]);
    }

    // rule: 2.4.7
    #[test]
    fn wrapping_and_saturating_operators() {
        assert_lexes(
            "+% -% *% +| -| *| <<| +%= -%= *%= +|= -|= *|= <<|=",
            &[
                tt![+%],
                tt![-%],
                tt![*%],
                tt![+|],
                tt![-|],
                tt![*|],
                tt![<<|],
                tt![+%=],
                tt![-%=],
                tt![*%=],
                tt![+|=],
                tt![-|=],
                tt![*|=],
                tt![<<|=],
            ],
        );
        assert_lexes("a+%b", &[tt![ident], tt![+%], tt![ident]]);
        assert_lexes(
            "a + |x| x",
            &[tt![ident], tt![+], tt![|], tt![ident], tt![|], tt![ident]],
        );
    }

    #[test]
    fn declarations_and_module_attributes() {
        assert_lexes("x := 1", &[tt![ident], tt![:=], tt![int_lit]]);
        assert_lexes("x: T = e", &[tt![ident], tt![:], tt![ident], tt![=], tt![ident]]);
        assert_lexes("#![a]", &[tt![#], tt![!], tt!['['], tt![ident], tt![']']]);
    }

    // rule: 2.3.8
    #[test]
    fn number_suffixes() {
        assert_eq!(value("5u3"), "5 u3");
        assert_eq!(value("0xFFu8"), "255 u8");
        assert_eq!(value("0b101i64"), "5 i64");
        assert_eq!(value("0o17_u16"), "15 u16");
        assert_eq!(value("1_000i64"), "1000 i64");
        assert_eq!(value("7usize"), "7 usize");
        assert_eq!(value("2.0f32"), "2.0 f32");
        assert_eq!(value("2f32"), "2.0 f32");
        assert_eq!(value("1e3f64"), "1000.0 f64");
        assert_eq!(value("0x1f32"), "7986");
    }

    // rule: 2.4.8
    #[test]
    fn double_star() {
        assert_lexes("[0 ** 4]", &[tt!['['], tt![int_lit], tt![**], tt![int_lit], tt![']']]);
        assert_lexes("**p *= 1", &[tt![**], tt![ident], tt![*=], tt![int_lit]]);
    }

    #[test]
    fn vector_arrangements() {
        assert_lexes(
            "v0.4s v1.16b v2.s",
            &[
                tt![ident],
                tt![.],
                tt![suffixed],
                tt![ident],
                tt![.],
                tt![suffixed],
                tt![ident],
                tt![.],
                tt![ident],
            ],
        );
    }
}
