//! `@print`, `@println` and `@format`: format strings, expanded here into
//! ordinary calls (section 11.3 of the language definition).
//!
//! ```text
//! @println("{a + b:>5} items")
//! ```
//!
//! becomes a block that makes a `Formatter` and calls it once per run of
//! text and once per piece, each piece's expression parsed from the
//! literal's own source text, so its errors point inside the string:
//!
//! ```text
//! {
//!     var fmt# = @formatter(true);
//!     fmt#.value(&(a + b), .{ fill: ' ', align: .Right, width: 5, ... });
//!     fmt#.write_str(" items\n");
//! }
//! ```
//!
//! `fmt#` is a name no program can write, so a piece's expression never
//! sees it. `@format` ends with `fmt#.finish()`, its `String`.
//!
//! The literal is read from its source text, not its value: a piece is the
//! text between `{` and its matching `}`, which may not hold `"` or `\`, so
//! it reads the same in both. Text between pieces keeps its escapes until
//! it is decoded with the rest of the literal's rules.

use super::{ParseErrorKind, Parser};
use crate::{
    syntax::{
        ast::*,
        lexer::{self, LexErrorKind},
        span::Span,
        token::Token,
    },
    tt,
};

/// The builtins that take a format string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Form {
    /// `@print`: writes to the output.
    Print,
    /// `@println`: writes to the output, then a newline.
    Println,
    /// `@format`: gives a `String`.
    Format,
}

const FORMS: &[(&str, Form)] = &[
    ("print", Form::Print),
    ("println", Form::Println),
    ("format", Form::Format),
];

/// The form a builtin named `name` takes, if it takes a format string.
pub(super) fn form(name: &str) -> Option<Form> {
    FORMS.iter().find(|(n, _)| *n == name).map(|&(_, form)| form)
}

/// The characters that choose an alignment in a spec, and the variant of
/// `Align` each names.
const ALIGNS: &[(char, &str)] = &[('<', "Left"), ('^', "Center"), ('>', "Right")];

/// The letters that end a spec: the variant of `FormatKind` each names, and
/// the `Formatter` method that shows a value in that form, which says what
/// the value's type must implement.
const KINDS: &[(char, &str, &str)] = &[
    ('?', "Debug", "debug"),
    ('x', "LowerHex", "radix"),
    ('X', "UpperHex", "radix"),
    ('b', "Binary", "radix"),
    ('o', "Octal", "radix"),
    ('e', "Exponent", "exponent"),
];

/// A spec read from the text after a piece's `:`.
struct Spec {
    fill: char,
    /// The variant of `Align`.
    align: &'static str,
    width: u64,
    precision: Option<u64>,
    plus: bool,
    alternate: bool,
    zero: bool,
    /// The variant of `FormatKind`, and the method that shows the value.
    kind: &'static str,
    method: &'static str,
}

impl Default for Spec {
    fn default() -> Self {
        Spec {
            fill: ' ',
            align: "Default",
            width: 0,
            precision: None,
            plus: false,
            alternate: false,
            zero: false,
            kind: "Display",
            method: "value",
        }
    }
}

/// Reads `text`, everything after a piece's `:`, as
/// `[[fill]align][+][#][0][width][.precision][kind]`. `None` when it does
/// not fit that form.
fn parse_spec(text: &str) -> Option<Spec> {
    let mut spec = Spec::default();
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    let align = |c: Option<&char>| {
        c.and_then(|c| ALIGNS.iter().find(|(a, _)| a == c))
            .map(|&(_, name)| name)
    };
    // A fill is any character, but only before an alignment.
    if let Some(name) = align(chars.get(1)) {
        spec.fill = chars[0];
        spec.align = name;
        at = 2;
    } else if let Some(name) = align(chars.first()) {
        spec.align = name;
        at = 1;
    }
    let flag = |at: &mut usize, c: char| {
        let found = chars.get(*at) == Some(&c);
        *at += usize::from(found);
        found
    };
    spec.plus = flag(&mut at, '+');
    spec.alternate = flag(&mut at, '#');
    spec.zero = flag(&mut at, '0');
    // Decimal digits at `at`: none, or their value, or `Err` when it does
    // not fit a `u64`.
    let number = |at: &mut usize| -> Result<Option<u64>, ()> {
        let digits: String = chars[*at..].iter().take_while(|c| c.is_ascii_digit()).collect();
        *at += digits.len();
        match digits.is_empty() {
            true => Ok(None),
            false => digits.parse().map(Some).map_err(|_| ()),
        }
    };
    spec.width = number(&mut at).ok()?.unwrap_or(0);
    if flag(&mut at, '.') {
        spec.precision = Some(number(&mut at).ok()??);
    }
    if let Some(&(_, kind, method)) = chars.get(at).and_then(|c| KINDS.iter().find(|(k, _, _)| k == c)) {
        spec.kind = kind;
        spec.method = method;
        at += 1;
    }
    (at == chars.len()).then_some(spec)
}

/// Where a piece's expression and spec lie in the source.
struct Piece {
    /// The whole piece, braces included.
    span: Span,
    expr: Span,
    /// The text after the `:`, if any.
    spec: Option<Span>,
    /// Whether it holds `"` or `\`, which was reported.
    quoted: bool,
}

impl<'a> Parser<'a> {
    /// `@print(...)`, `@println(...)` or `@format(...)`, whose name token
    /// has been consumed: `'(' STRING ')'`, expanded into a block.
    pub(super) fn format_call(&mut self, start: u32, form: Form) -> ExprId {
        self.expect(tt!['(']);
        let literal = self.token();
        if literal.kind != tt![str_lit] {
            self.error_expected("a format string literal");
            self.comma_list(tt![')'], |p| p.expr());
            return self.new_expr(ExprKind::Error, self.span_from(start));
        }
        self.advance();
        // The argument list may end with a comma, as every list may.
        self.advance_if(tt![,]);
        self.expect(tt![')']);
        let span = self.span_from(start);

        let fmt = Ident { name: self.interner.intern("fmt#"), span };
        let mut stmts = Vec::new();
        // `var fmt# = @formatter(output);`
        let output = self.new_expr(ExprKind::Lit(Lit::Bool(form != Form::Format)), span);
        let args = self.ast.alloc_list(&[output]);
        let make = Ident { name: self.interner.intern("formatter"), span };
        let value = self.new_expr(ExprKind::Builtin { name: make, args }, span);
        let pat = self.new_pat(PatKind::Bind { name: fmt, mutable: true }, span);
        let kind = StmtKind::Let {
            mutable: true,
            pat,
            ty: None,
            value: Some(value),
            otherwise: None,
        };
        stmts.push(self.new_stmt(kind, span));

        // The literal's body, between its quotes, and where it starts.
        let literal_text = self.text(literal.span);
        let body = &literal_text[1..(literal_text.len() - 1)];
        let base = literal.span.start + 1;
        let mut text = String::new();
        let mut at = 0;
        let bytes = body.as_bytes();
        while at < bytes.len() {
            match (bytes[at], bytes.get(at + 1)) {
                (b'{', Some(b'{')) | (b'}', Some(b'}')) => {
                    text.push(bytes[at] as char);
                    at += 2;
                }
                (b'{', _) => {
                    self.flush_text(&mut text, fmt, span, &mut stmts);
                    match self.piece(body, base, at) {
                        Some(piece) => {
                            at = (piece.span.end - base) as usize;
                            if let Some(call) = self.piece_call(fmt, &piece) {
                                stmts.push(call);
                            }
                        }
                        // Never closed: the rest of the literal is in it.
                        None => at = bytes.len(),
                    }
                }
                (b'}', _) => {
                    let at_brace = base + at as u32;
                    self.error(ParseErrorKind::UnmatchedFormatBrace, Span::new(at_brace, at_brace + 1));
                    at += 1;
                }
                // An escape is kept whole, so the braces of `\u{...}` are not
                // read as a piece.
                (b'\\', next) => {
                    let len = match next {
                        Some(b'u') => body[at..].find('}').map_or(2, |end| end + 1),
                        Some(b'x') => 4,
                        _ => 2,
                    };
                    let end = (at + len).min(bytes.len());
                    text.push_str(&body[at..end]);
                    at = end;
                }
                _ => {
                    let c = body[at..].chars().next().expect("inside the body");
                    text.push(c);
                    at += c.len_utf8();
                }
            }
        }
        if form == Form::Println {
            text.push_str("\\n");
        }
        self.flush_text(&mut text, fmt, span, &mut stmts);

        // `@format` gives `fmt#.finish()`.
        let tail = (form == Form::Format).then(|| {
            let receiver = self.new_expr(ExprKind::Name(fmt), span);
            self.method_call(receiver, "finish", &[], span)
        });
        let stmts = self.ast.alloc_list(&stmts);
        self.new_expr(ExprKind::Block(Block { stmts, tail, span }), span)
    }

    /// `fmt#.write_str("text")` for the text gathered so far, which still
    /// holds its escapes, then empties it.
    fn flush_text(&mut self, text: &mut String, fmt: Ident, span: Span, stmts: &mut Vec<StmtId>) {
        if text.is_empty() {
            return;
        }
        // The text is part of a literal the lexer accepted.
        let Some(value) = lexer::unescape(text) else {
            let what = "a run of a format string holds an escape its literal did not";
            self.error(ParseErrorKind::Internal { what }, span);
            text.clear();
            return;
        };
        text.clear();
        let value = self.interner.intern(&value);
        let lit = self.new_expr(ExprKind::Lit(Lit::Str(value)), span);
        let receiver = self.new_expr(ExprKind::Name(fmt), span);
        let call = self.method_call(receiver, "write_str", &[lit], span);
        stmts.push(self.new_stmt(StmtKind::Expr { expr: call, semi: true }, span));
    }

    /// The piece starting at the `{` at `open` in `body`, whose first byte
    /// is at `base` in the source, after checking it holds no `"` or `\`.
    /// `None` when it is never closed, which is reported.
    fn piece(&mut self, body: &str, base: u32, open: usize) -> Option<Piece> {
        let bytes = body.as_bytes();
        let abs = |i: usize| base + i as u32;
        let mut depth = 0u32;
        let mut colon = None;
        let mut quoted = false;
        let mut at = open + 1;
        while at < bytes.len() {
            match bytes[at] {
                b'(' | b'[' | b'{' => depth += 1,
                b'}' if depth == 0 => {
                    let end = colon.unwrap_or(at);
                    let piece = Piece {
                        span: Span::new(abs(open), abs(at + 1)),
                        expr: Span::new(abs(open + 1), abs(end)),
                        spec: colon.map(|colon| Span::new(abs(colon + 1), abs(at))),
                        quoted,
                    };
                    if quoted {
                        self.error(ParseErrorKind::QuoteInFormatPiece, piece.span);
                    }
                    return Some(piece);
                }
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b'"' | b'\\' => quoted = true,
                // A character literal of one character, which may be a brace.
                b'\'' if body[(at + 1)..].chars().nth(1) == Some('\'') => {
                    at += 1 + body[(at + 1)..].chars().next().map_or(0, char::len_utf8);
                }
                // The first `:` outside brackets that is not half of `::`
                // starts the spec.
                b':' if (depth == 0)
                    && colon.is_none()
                    && (bytes[at - 1] != b':')
                    && (bytes.get(at + 1) != Some(&b':')) =>
                {
                    colon = Some(at);
                }
                _ => {}
            }
            at += 1;
        }
        self.error(ParseErrorKind::UnclosedFormatPiece, Span::new(abs(open), abs(open + 1)));
        None
    }

    /// The statement that shows one piece: `fmt#.method(&(expr), spec)`.
    /// `None` when the piece's expression or spec is missing or invalid,
    /// which is reported.
    fn piece_call(&mut self, fmt: Ident, piece: &Piece) -> Option<StmtId> {
        if piece.quoted {
            return None;
        }
        let spec = match piece.spec {
            Some(span) => match parse_spec(self.text(span)) {
                Some(spec) => spec,
                None => {
                    self.error(ParseErrorKind::InvalidFormatSpec, span);
                    return None;
                }
            },
            None => Spec::default(),
        };
        if self.text(piece.expr).trim().is_empty() {
            self.error(ParseErrorKind::EmptyFormatPiece, piece.span);
            return None;
        }
        let expr = self.piece_expr(piece.expr)?;
        let span = piece.span;
        let paren = self.new_expr(ExprKind::Paren(expr), span);
        let borrowed = self.new_expr(ExprKind::Unary { op: UnOp::Ref, operand: paren }, span);
        let literal = self.spec_literal(&spec, span);
        let receiver = self.new_expr(ExprKind::Name(fmt), span);
        let call = self.method_call(receiver, spec.method, &[borrowed, literal], span);
        Some(self.new_stmt(StmtKind::Expr { expr: call, semi: true }, span))
    }

    /// Parses the expression at `span`, part of a string literal, as if it
    /// stood alone: its tokens and literals replace the parser's while it
    /// is read. Tokens it splits are its own, so they leave the split log
    /// with it, and a rewind of the file's tokens never touches them.
    fn piece_expr(&mut self, span: Span) -> Option<ExprId> {
        // Part of a file the lexer accepted, so never too large.
        let Ok(lexed) = lexer::tokenize(self.text(span)) else {
            let what = "a format piece is larger than the file holding it";
            self.error(ParseErrorKind::Internal { what }, span);
            return None;
        };
        let shift = |s: Span| Span::new(s.start + span.start, s.end + span.start);
        for error in &lexed.errors {
            let kind = match error.kind {
                LexErrorKind::Internal { what } => ParseErrorKind::Internal { what },
                kind => ParseErrorKind::InFormatPiece(kind),
            };
            self.error(kind, shift(error.span));
        }
        let tokens: Vec<Token> = lexed
            .tokens
            .iter()
            .filter(|token| token.kind != tt![doc_comment])
            .map(|token| Token { kind: token.kind, span: shift(token.span) })
            .collect();
        let literals = lexed
            .literals
            .into_iter()
            .map(|(start, value)| (start + span.start, value))
            .collect();
        let saved_tokens = std::mem::replace(&mut self.tokens, tokens);
        let saved_literals = std::mem::replace(&mut self.literals, literals);
        let saved_docs = std::mem::take(&mut self.doc_at);
        let (saved_pos, saved_end, saved_splits) = (self.pos, self.last_end, self.split_log.len());
        self.pos = 0;
        let expr = self.expr();
        if !self.at(tt![eof]) {
            self.error_expected("`:` or `}`");
        }
        self.tokens = saved_tokens;
        self.literals = saved_literals;
        self.doc_at = saved_docs;
        self.pos = saved_pos;
        self.last_end = saved_end;
        self.split_log.truncate(saved_splits);
        Some(expr)
    }

    /// The `FormatSpec` literal for `spec`: `.{ fill: ' ', align: .Right, ... }`,
    /// typed by the method it is passed to.
    fn spec_literal(&mut self, spec: &Spec, span: Span) -> ExprId {
        let int = |p: &mut Self, value: u64| p.new_expr(ExprKind::Lit(Lit::Int(value)), span);
        let fill = self.new_expr(ExprKind::Lit(Lit::Char(spec.fill)), span);
        let align = self.variant(spec.align, span);
        let width = int(self, spec.width);
        let precision = match spec.precision {
            Some(digits) => int(self, digits),
            None => self.new_expr(ExprKind::Lit(Lit::Null), span),
        };
        let flag = |p: &mut Self, set: bool| p.new_expr(ExprKind::Lit(Lit::Bool(set)), span);
        let plus = flag(self, spec.plus);
        let alternate = flag(self, spec.alternate);
        let zero = flag(self, spec.zero);
        let kind = self.variant(spec.kind, span);
        let fields = [
            ("fill", fill),
            ("align", align),
            ("width", width),
            ("precision", precision),
            ("plus", plus),
            ("alternate", alternate),
            ("zero", zero),
            ("kind", kind),
        ];
        let inits: Vec<FieldInit> = fields
            .into_iter()
            .map(|(name, value)| FieldInit::Named {
                name: Ident { name: self.interner.intern(name), span },
                value,
            })
            .collect();
        let fields = self.ast.alloc_list(&inits);
        self.new_expr(ExprKind::StructLit { ty: None, fields }, span)
    }

    /// `.name`, an enum variant typed by where it is used.
    fn variant(&mut self, name: &str, span: Span) -> ExprId {
        let name = Ident { name: self.interner.intern(name), span };
        self.new_expr(ExprKind::EnumLit(name), span)
    }

    /// `receiver.method(args)`.
    fn method_call(&mut self, receiver: ExprId, method: &str, args: &[ExprId], span: Span) -> ExprId {
        let name = Ident { name: self.interner.intern(method), span };
        let callee = self.new_expr(ExprKind::Field { base: receiver, name: FieldName::Named(name) }, span);
        let args = self.ast.alloc_list(args);
        self.new_expr(ExprKind::Call { callee, inferred: None, args }, span)
    }
}
