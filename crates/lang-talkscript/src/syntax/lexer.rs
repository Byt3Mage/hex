use thiserror::Error;

use super::{
    span::Span,
    token::{Token, TokenKind, keyword},
};
use crate::tt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum LexErrorKind {
    #[error("unexpected character {0:?}")]
    UnexpectedChar(char),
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
    #[error("invalid escape sequence")]
    InvalidEscape,
    #[error("`\\x` escapes must be at most 0x7F")]
    HexEscapeOutOfRange,
    #[error("invalid unicode escape; expected `\\u{{...}}` with 1 to 6 hex digits")]
    InvalidUnicodeEscape,
    #[error("invalid digit for a base-{base} literal")]
    InvalidDigit { base: u32 },
    #[error("base-{base} literal has no digits")]
    MissingDigits { base: u32 },
    #[error("expected digits after the exponent")]
    MissingExponentDigits,
    #[error("numeric literals cannot have a suffix")]
    InvalidNumberSuffix,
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
    pub errors: Vec<LexError>,
}

pub fn tokenize(src: &str) -> Result<LexOutput, SourceTooLarge> {
    if src.len() > (u32::MAX as usize) {
        return Err(SourceTooLarge { len: src.len() });
    }
    let start = if src.starts_with('\u{FEFF}') { '\u{FEFF}'.len_utf8() } else { 0 };
    let mut lexer = Lexer {
        src,
        bytes: src.as_bytes(),
        pos: start,
        tokens: Vec::with_capacity((src.len() / 4) + 1),
        errors: Vec::new(),
    };
    lexer.run();
    Ok(LexOutput { tokens: lexer.tokens, errors: lexer.errors })
}

struct Lexer<'src> {
    src: &'src str,
    bytes: &'src [u8],
    pos: usize,
    tokens: Vec<Token>,
    errors: Vec<LexError>,
}

impl<'src> Lexer<'src> {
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

    /// Advances past one UTF-8 encoded character. `pos` must be on a char boundary.
    fn bump_char(&mut self) {
        if let Some(byte) = self.peek() {
            self.pos += utf8_len(byte);
        }
    }

    fn token(&mut self, kind: TokenKind, start: usize) {
        self.tokens.push(Token { kind, span: span(start, self.pos) });
    }

    fn error(&mut self, kind: LexErrorKind, start: usize, end: usize) {
        self.errors.push(LexError { kind, span: span(start, end) });
    }

    fn at_doc_comment(&self) -> bool {
        self.peek() == Some(b'/')
            && self.peek_at(1) == Some(b'/')
            && self.peek_at(2) == Some(b'/')
            && self.peek_at(3) != Some(b'/')
    }

    fn skip_trivia(&mut self) {
        loop {
            match (self.peek(), self.peek_at(1)) {
                (Some(b' ' | b'\t' | b'\n' | b'\r'), _) => self.pos += 1,
                (Some(b'/'), Some(b'/')) if !self.at_doc_comment() => self.skip_line_comment(),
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
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident(),
            b'0'..=b'9' => self.lex_number(),
            b'"' => self.lex_string(),
            b'\'' => self.lex_char(),
            b'/' if self.at_doc_comment() => self.lex_doc_comment(),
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

    fn consume_decimal_digits(&mut self) {
        while matches!(self.peek(), Some(b'0'..=b'9' | b'_')) {
            self.pos += 1;
        }
    }

    /// True when the previous token is a `.` ending exactly at `start`, as in `t.0`.
    fn follows_dot(&self, start: usize) -> bool {
        let last = self.tokens.last();
        last.is_some_and(|t| t.kind == tt![.] && (t.span.end as usize) == start)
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

        if !field_index {
            if (self.peek() == Some(b'.')) && matches!(self.peek_at(1), Some(b'0'..=b'9')) {
                self.pos += 1;
                self.consume_decimal_digits();
                kind = tt![float_lit];
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.consume_decimal_digits();
                    kind = tt![float_lit];
                } else {
                    self.consume_ident_tail();
                    self.error(LexErrorKind::MissingExponentDigits, start, self.pos);
                    return tt![error];
                }
            }
        }

        if matches!(self.peek(), Some(byte) if is_ident_continue(byte)) {
            self.consume_ident_tail();
            self.error(LexErrorKind::InvalidNumberSuffix, start, self.pos);
            return tt![error];
        }
        kind
    }

    fn lex_radix(&mut self, start: usize, base: u32) -> TokenKind {
        self.pos += 2;
        let mut digits: usize = 0;
        let mut invalid_at: Option<usize> = None;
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
                invalid_at = Some(self.pos);
            }
            self.pos += 1;
        }
        if let Some(at) = invalid_at {
            self.error(LexErrorKind::InvalidDigit { base }, at, at + 1);
            return tt![error];
        }
        if digits == 0 {
            self.error(LexErrorKind::MissingDigits { base }, start, self.pos);
            return tt![error];
        }
        tt![int_lit]
    }

    fn lex_string(&mut self) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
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
                Some(b'\\') => {
                    if !self.lex_escape() {
                        ok = false;
                    }
                }
                Some(_) => self.bump_char(),
            }
        }
        if ok { tt![str_lit] } else { tt![error] }
    }

    fn lex_char(&mut self) -> TokenKind {
        let start = self.pos;
        self.pos += 1;
        let mut ok = true;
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
                    if !self.lex_escape() {
                        ok = false;
                    }
                    count += 1;
                }
                Some(_) => {
                    self.bump_char();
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
        if ok { tt![char_lit] } else { tt![error] }
    }

    /// Validates one escape sequence starting at `\`. Returns `false` if it is
    /// invalid; the diagnostic is already recorded unless input ended.
    fn lex_escape(&mut self) -> bool {
        let start = self.pos;
        self.pos += 1;
        match self.peek() {
            Some(b'n' | b'r' | b't' | b'0' | b'\\' | b'\'' | b'"') => {
                self.pos += 1;
                true
            }
            Some(b'x') => {
                self.pos += 1;
                self.lex_hex_escape(start)
            }
            Some(b'u') => {
                self.pos += 1;
                self.lex_unicode_escape(start)
            }
            Some(_) => {
                self.bump_char();
                self.error(LexErrorKind::InvalidEscape, start, self.pos);
                false
            }
            None => false,
        }
    }

    fn lex_hex_escape(&mut self, start: usize) -> bool {
        let mut value: u32 = 0;
        for _ in 0..2 {
            match self.peek() {
                Some(byte) if byte.is_ascii_hexdigit() => {
                    value = (value * 16) + hex_value(byte);
                    self.pos += 1;
                }
                _ => {
                    self.error(LexErrorKind::InvalidEscape, start, self.pos);
                    return false;
                }
            }
        }
        if value > 0x7F {
            self.error(LexErrorKind::HexEscapeOutOfRange, start, self.pos);
            return false;
        }
        true
    }

    fn lex_unicode_escape(&mut self, start: usize) -> bool {
        if !self.consume(b'{') {
            self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
            return false;
        }
        let mut value: u32 = 0;
        let mut digits: u32 = 0;
        loop {
            match self.peek() {
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                Some(byte) if byte.is_ascii_hexdigit() => {
                    if digits < 6 {
                        value = (value * 16) + hex_value(byte);
                    }
                    digits += 1;
                    self.pos += 1;
                }
                _ => {
                    self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
                    return false;
                }
            }
        }
        if (digits == 0) || (digits > 6) || char::from_u32(value).is_none() {
            self.error(LexErrorKind::InvalidUnicodeEscape, start, self.pos);
            return false;
        }
        true
    }

    fn lex_doc_comment(&mut self) -> TokenKind {
        self.pos += 3;
        self.skip_line_comment();
        tt![doc_comment]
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
            b'?' => tt![?],
            b'~' => tt![~],
            b':' => {
                if self.consume(b':') {
                    tt![::]
                } else {
                    tt![:]
                }
            }
            b'.' => {
                if self.consume(b'.') {
                    self.with_eq(tt![..], tt![..=])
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
            b'!' => {
                if self.consume(b'=') {
                    tt![!=]
                } else {
                    self.error(LexErrorKind::UnexpectedChar('!'), start, self.pos);
                    tt![error]
                }
            }
            b'<' => {
                if self.consume(b'<') {
                    self.with_eq(tt![<<], tt![<<=])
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
                } else {
                    self.with_eq(tt![-], tt![-=])
                }
            }
            b'+' => self.with_eq(tt![+], tt![+=]),
            b'*' => self.with_eq(tt![*], tt![*=]),
            b'/' => self.with_eq(tt![/], tt![/=]),
            b'%' => self.with_eq(tt![%], tt![%=]),
            b'&' => self.with_eq(tt![&], tt![&=]),
            b'|' => self.with_eq(tt![|], tt![|=]),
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

fn is_ident_continue(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || (byte == b'_')
}

fn utf8_len(lead: u8) -> usize {
    match lead {
        0x00..=0x7F => 1,
        0xC0..=0xDF => 2,
        0xE0..=0xEF => 3,
        _ => 4,
    }
}

fn hex_value(byte: u8) -> u32 {
    match byte {
        b'0'..=b'9' => u32::from(byte - b'0'),
        b'a'..=b'f' => u32::from(byte - b'a') + 10,
        b'A'..=b'F' => u32::from(byte - b'A') + 10,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lex(src: &str) -> LexOutput {
        tokenize(src).expect("test sources are small")
    }

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(src).tokens.iter().map(|token| token.kind).collect()
    }

    fn error_kinds(src: &str) -> Vec<LexErrorKind> {
        lex(src).errors.iter().map(|error| error.kind).collect()
    }

    #[test]
    fn identifiers_and_keywords() {
        assert_eq!(
            kinds("fn foo _ _bar Self self comptime is and"),
            vec![
                tt![fn],
                tt![ident],
                tt![_],
                tt![ident],
                tt![Self],
                tt![self],
                tt![comptime],
                tt![is],
                tt![and],
                tt![eof]
            ]
        );
    }

    #[test]
    fn punctuation_uses_maximal_munch() {
        assert_eq!(
            kinds(":: : .. ..= . => -> == != <= >= << >>= ?"),
            vec![
                tt![::],
                tt![:],
                tt![..],
                tt![..=],
                tt![.],
                tt![=>],
                tt![->],
                tt![==],
                tt![!=],
                tt![<=],
                tt![>=],
                tt![<<],
                tt![>>=],
                tt![?],
                tt![eof]
            ]
        );
    }

    #[test]
    fn numbers() {
        assert_eq!(
            kinds("42 1_000 0xFF 0b1010 0o17 3.14 1e10 2.5e-3 1..2"),
            vec![
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![int_lit],
                tt![float_lit],
                tt![float_lit],
                tt![float_lit],
                tt![int_lit],
                tt![..],
                tt![int_lit],
                tt![eof]
            ]
        );
    }

    #[test]
    fn field_index_does_not_become_float() {
        assert_eq!(
            kinds("t.0.1"),
            vec![tt![ident], tt![.], tt![int_lit], tt![.], tt![int_lit], tt![eof]]
        );
    }

    #[test]
    fn method_call_on_integer() {
        assert_eq!(
            kinds("1.max(2)"),
            vec![
                tt![int_lit],
                tt![.],
                tt![ident],
                tt!['('],
                tt![int_lit],
                tt![')'],
                tt![eof]
            ]
        );
    }

    #[test]
    fn number_errors() {
        assert_eq!(error_kinds("0x"), vec![LexErrorKind::MissingDigits { base: 16 }]);
        assert_eq!(error_kinds("0b102"), vec![LexErrorKind::InvalidDigit { base: 2 }]);
        assert_eq!(error_kinds("12px"), vec![LexErrorKind::InvalidNumberSuffix]);
        assert_eq!(error_kinds("1e+"), vec![LexErrorKind::MissingExponentDigits]);
        assert_eq!(kinds("12px"), vec![tt![error], tt![eof]]);
    }

    #[test]
    fn strings() {
        assert_eq!(kinds(r#""a\n\u{1F600}\x41 é""#), vec![tt![str_lit], tt![eof]]);
        assert!(lex(r#""a\n\u{1F600}\x41 é""#).errors.is_empty());
        assert_eq!(error_kinds(r#""bad\q""#), vec![LexErrorKind::InvalidEscape]);
        assert_eq!(error_kinds(r#""\xFF""#), vec![LexErrorKind::HexEscapeOutOfRange]);
        assert_eq!(error_kinds(r#""\u{110000}""#), vec![LexErrorKind::InvalidUnicodeEscape]);
        assert_eq!(error_kinds("\"open"), vec![LexErrorKind::UnterminatedString]);
        assert_eq!(kinds("\"open"), vec![tt![error], tt![eof]]);
    }

    #[test]
    fn chars() {
        assert_eq!(
            kinds(r"'a' '\n' '' 'ab' 'é'"),
            vec![
                tt![char_lit],
                tt![char_lit],
                tt![error],
                tt![error],
                tt![char_lit],
                tt![eof]
            ]
        );
        assert_eq!(
            error_kinds(r"'a' '\n' '' 'ab' 'é'"),
            vec![LexErrorKind::EmptyChar, LexErrorKind::CharTooLong]
        );
        assert_eq!(error_kinds("'a\nb"), vec![LexErrorKind::UnterminatedChar]);
    }

    #[test]
    fn comments() {
        assert_eq!(
            kinds("a /* x /* y */ z */ b // c\n/// doc\n//// plain\nd"),
            vec![tt![ident], tt![ident], tt![doc_comment], tt![ident], tt![eof]]
        );
        assert_eq!(
            error_kinds("a /* never closed"),
            vec![LexErrorKind::UnterminatedBlockComment]
        );
    }

    #[test]
    fn unexpected_characters() {
        assert_eq!(
            kinds("a @ é !"),
            vec![tt![ident], tt![error], tt![error], tt![error], tt![eof]]
        );
        assert_eq!(
            error_kinds("a @ é !"),
            vec![
                LexErrorKind::UnexpectedChar('@'),
                LexErrorKind::UnexpectedChar('é'),
                LexErrorKind::UnexpectedChar('!')
            ]
        );
    }

    #[test]
    fn spans_cover_source_text() {
        let src = "let x = 0xFF;";
        let output = lex(src);
        let texts: Vec<&str> = output.tokens.iter().map(|token| token.span.text(src)).collect();
        assert_eq!(texts, vec!["let", "x", "=", "0xFF", ";", ""]);
    }

    #[test]
    fn leading_bom_is_skipped() {
        assert_eq!(kinds("\u{FEFF}fn"), vec![tt![fn], tt![eof]]);
    }

    #[test]
    fn split_closing_angles() {
        let token = lex(">>=").tokens[0];
        let (first, rest) = token.split_first_gt().expect("`>>=` splits");
        assert_eq!(first.kind, tt![>]);
        assert_eq!(first.span, Span::new(0, 1));
        assert_eq!(rest.kind, tt![>=]);
        assert_eq!(rest.span, Span::new(1, 3));
        assert!(lex("+").tokens[0].split_first_gt().is_none());
    }
}
