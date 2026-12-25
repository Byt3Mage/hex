//! `@fmt`: format strings, expanded here into an ordinary call (section 11.3
//! of the language definition).
//!
//! ```text
//! @fmt("{a + b:>5} items")
//! ```
//!
//! becomes a call of `core::fmt::args` with a tuple of what the pieces
//! borrow, each parsed from the literal's own source text, so its errors
//! point inside the string, and a closure that shows them in order:
//!
//! ```text
//! core#::fmt::args(.{ &(a + b) }, |values#, out#| {
//!     try out#.value(values#.0, .{ fill: ' ', align: .right, width: 5, ... });
//!     out#.write_str(" items")
//! })
//! ```
//!
//! A name that ends in `#` is one no program can write, so a piece's
//! expression never sees it, and `core#` is `core` whatever that name means
//! where the string is written.
//!
//! The literal is read from its source text, not its value: a piece is the
//! text between `{` and its matching `}`, which may not hold `"` or `\`, so
//! it reads the same in both. Text between pieces keeps its escapes until
//! it is decoded with the rest of the literal's rules.

use super::{ParseErrorKind, Parser};
use crate::{
    ast::*,
    lexer::{self, LexErrorKind},
    span::Span,
    token::Token,
    tt,
};

/// The name of the package `core` in what a format string expands to.
pub const CORE: &str = "core#";

/// The characters that choose an alignment in a spec, and the variant of
/// `Align` each names.
const ALIGNS: &[(char, &str)] = &[('<', "left"), ('^', "center"), ('>', "right")];

/// The letters that end a spec: the variant of `FormatKind` each names, and
/// the `Formatter` method that shows a value in that form, which says what
/// the value's type must implement.
const KINDS: &[(char, &str, &str)] = &[
    ('?', "debug", "debug"),
    ('x', "lower_hex", "radix"),
    ('X', "upper_hex", "radix"),
    ('b', "binary", "radix"),
    ('o', "octal", "radix"),
    ('e', "exponent", "exponent"),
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
            align: "default",
            width: 0,
            precision: None,
            plus: false,
            alternate: false,
            zero: false,
            kind: "display",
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

/// What a format string becomes, while it is read. The tuple's elements and
/// the closure's statements are the lists the parser is building.
struct Expansion {
    span: Span,
    /// The closure's parameters: the tuple, and the `Formatter`.
    values: Ident,
    out: Ident,
    /// How many elements the tuple has.
    pieces: u32,
    /// The last call made: the closure's value, unless another follows it.
    last: Option<ExprId>,
    /// The text since the last piece, which still holds its escapes.
    text: String,
}

impl Parser<'_> {
    /// `@fmt(...)`, whose name token has been consumed: `'(' STRING ')'`.
    pub(super) fn fmt_call(&mut self, start: u32) -> ExprId {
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
        let mut fmt = Expansion {
            span,
            values: self.hidden("values#", span),
            out: self.hidden("out#", span),
            pieces: 0,
            last: None,
            text: String::new(),
        };
        let values = self.ast.begin::<FieldInit>();
        let stmts = self.ast.begin::<StmtId>();
        self.pieces(literal.span, &mut fmt);
        if fmt.last.is_none() {
            fmt.last = Some(self.write_text(&fmt, ""));
        }
        let stmts = self.ast.finish(stmts);
        let fields = self.ast.finish(values);

        let values = self.new_expr(ExprKind::StructLit { ty: None, fields }, span);
        let body = Block { stmts, tail: fmt.last, span };
        let body = self.new_expr(ExprKind::Block(body), span);
        let params = [fmt.values, fmt.out].map(|name| Param {
            user_attrs: List::default(),
            comptime: false,
            pat: self.new_pat(PatKind::Bind { name, mutable: false }, span),
            ty: None,
            fields: List::default(),
            span,
        });
        let params = self.ast.alloc_list(&params);
        let show = ExprKind::Closure { moves: false, params, ret: None, body };
        let show = self.new_expr(show, span);

        let mut callee = self.hidden(CORE, span);
        let mut path = self.new_expr(ExprKind::Name(callee), span);
        for name in ["fmt", "args"] {
            callee = self.hidden(name, span);
            path = self.new_expr(ExprKind::Path { base: path, name: callee }, span);
        }
        let args = self.ast.alloc_list(&[values, show]);
        self.new_expr(ExprKind::Call { callee: path, inferred: None, args }, span)
    }

    /// Reads the string literal at `literal`, adding what it shows to `fmt`.
    fn pieces(&mut self, literal: Span, fmt: &mut Expansion) {
        // The literal's body, between its quotes, and where it starts.
        let text = self.text(literal);
        let body = &text[1..(text.len() - 1)];
        let base = literal.start + 1;
        let bytes = body.as_bytes();
        let mut at = 0;
        while at < bytes.len() {
            match (bytes[at], bytes.get(at + 1)) {
                (b'{', Some(b'{')) | (b'}', Some(b'}')) => {
                    fmt.text.push(bytes[at] as char);
                    at += 2;
                }
                (b'{', _) => {
                    self.flush_text(fmt);
                    match self.piece(body, base, at) {
                        Some(piece) => {
                            at = (piece.span.end - base) as usize;
                            self.show_piece(fmt, &piece);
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
                    fmt.text.push_str(&body[at..end]);
                    at = end;
                }
                _ => {
                    // Plain text, up to what may mean something.
                    let len = body[at..].find(['{', '}', '\\']).unwrap_or(bytes.len() - at);
                    fmt.text.push_str(&body[at..(at + len)]);
                    at += len;
                }
            }
        }
        self.flush_text(fmt);
    }

    /// Adds `call` to the closure. The one before it is now a statement,
    /// `try call;`.
    fn show(&mut self, fmt: &mut Expansion, call: ExprId) {
        if let Some(operand) = fmt.last.replace(call) {
            let expr = self.new_expr(ExprKind::Unary { op: UnOp::Try, operand }, fmt.span);
            let stmt = self.new_stmt(StmtKind::Expr { expr, semi: true }, fmt.span);
            self.ast.push(stmt);
        }
    }

    /// Shows the text gathered so far, then empties it.
    fn flush_text(&mut self, fmt: &mut Expansion) {
        if !fmt.text.is_empty() {
            let call = self.write_text(fmt, &fmt.text);
            fmt.text.clear();
            self.show(fmt, call);
        }
    }

    /// `out#.write_str("text")`, for text with its escapes.
    fn write_text(&mut self, fmt: &Expansion, text: &str) -> ExprId {
        // The text is part of a literal the lexer accepted.
        let Some(value) = lexer::unescape(text, self.interner) else {
            let what = "a run of a format string holds an escape its literal did not";
            self.error(ParseErrorKind::Internal { what }, fmt.span);
            return self.new_expr(ExprKind::Error, fmt.span);
        };
        let value = self.new_expr(ExprKind::Lit(Lit::Str(value)), fmt.span);
        self.out_call(fmt, "write_str", &[value], fmt.span)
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

    /// Adds the borrow of a piece's expression to the tuple, and the call that
    /// shows it, `out#.method(values#.N, spec)`. A piece whose expression or
    /// spec is missing or invalid is reported and left out.
    fn show_piece(&mut self, fmt: &mut Expansion, piece: &Piece) {
        if piece.quoted {
            return;
        }
        let spec = match piece.spec.map(|span| (span, parse_spec(self.text(span)))) {
            Some((span, None)) => {
                self.error(ParseErrorKind::InvalidFormatSpec, span);
                return;
            }
            Some((_, Some(spec))) => spec,
            None => Spec::default(),
        };
        if self.text(piece.expr).trim().is_empty() {
            self.error(ParseErrorKind::EmptyFormatPiece, piece.span);
            return;
        }
        let span = piece.span;
        let Some(operand) = self.piece_expr(piece.expr) else {
            return;
        };
        let kind = ExprKind::Ref { mutable: false, origin: None, operand };
        let borrowed = self.new_expr(kind, span);
        self.ast.push(FieldInit::Positional(borrowed));

        let base = self.new_expr(ExprKind::Name(fmt.values), span);
        let name = FieldName::Index { index: fmt.pieces, span };
        fmt.pieces += 1;
        let value = self.new_expr(ExprKind::Field { base, name }, span);
        let spec_lit = self.spec_literal(&spec, span);
        let call = self.out_call(fmt, spec.method, &[value, spec_lit], span);
        self.show(fmt, call);
    }

    /// Parses the expression at `span`, part of a string literal, as if it
    /// stood alone: its tokens and literals replace the parser's while it
    /// is read. Tokens it splits are its own, so they leave the split log
    /// with it, and a rewind of the file's tokens never touches them.
    fn piece_expr(&mut self, span: Span) -> Option<ExprId> {
        // Part of a file the lexer accepted, so never too large.
        let Ok(mut lexed) = lexer::tokenize(self.text(span), self.interner) else {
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
        for Token { span, .. } in &mut lexed.tokens {
            *span = shift(*span);
        }
        for literal in &mut lexed.literals {
            literal.start += span.start;
        }
        let tokens = std::mem::replace(&mut self.tokens, lexed.tokens);
        let literals = std::mem::replace(&mut self.literals, lexed.literals);
        let docs = std::mem::take(&mut self.docs);
        let (pos, last_end, splits) = (self.pos, self.last_end, self.split_log.len());
        self.pos = 0;
        let expr = self.expr();
        if !self.at(tt![eof]) {
            self.error_expected("`:` or `}`");
        }
        self.tokens = tokens;
        self.literals = literals;
        self.docs = docs;
        self.pos = pos;
        self.last_end = last_end;
        self.split_log.truncate(splits);
        Some(expr)
    }

    /// The `FormatSpec` literal for `spec`: `.{ fill: ' ', align: .right, ... }`,
    /// typed by the method it is passed to.
    fn spec_literal(&mut self, spec: &Spec, span: Span) -> ExprId {
        let int = |value| ExprKind::Lit(Lit::Int(value));
        let flag = |set| ExprKind::Lit(Lit::Bool(set));
        let align = self.hidden(spec.align, span);
        let kind = self.hidden(spec.kind, span);
        let none = self.hidden("none", span);
        let fields = [
            ("fill", ExprKind::Lit(Lit::Char(spec.fill))),
            ("align", ExprKind::Variant(align)),
            ("width", int(spec.width)),
            ("precision", spec.precision.map_or(ExprKind::Variant(none), int)),
            ("plus", flag(spec.plus)),
            ("alternate", flag(spec.alternate)),
            ("zero", flag(spec.zero)),
            ("kind", ExprKind::Variant(kind)),
        ]
        .map(|(name, value)| FieldInit::Named {
            name: self.hidden(name, span),
            value: self.new_expr(value, span),
        });
        let fields = self.ast.alloc_list(&fields);
        self.new_expr(ExprKind::StructLit { ty: None, fields }, span)
    }

    /// `out#.method(args)`.
    fn out_call(&mut self, fmt: &Expansion, method: &str, args: &[ExprId], span: Span) -> ExprId {
        let base = self.new_expr(ExprKind::Name(fmt.out), span);
        let name = FieldName::Named(self.hidden(method, span));
        let callee = self.new_expr(ExprKind::Field { base, name }, span);
        let args = self.ast.alloc_list(args);
        self.new_expr(ExprKind::Call { callee, inferred: None, args }, span)
    }

    /// `name`, which the program does not write, at `span`.
    fn hidden(&mut self, name: &str, span: Span) -> Ident {
        Ident { name: self.interner.intern(name), span }
    }
}
