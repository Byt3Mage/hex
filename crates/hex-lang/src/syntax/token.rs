use super::span::Span;

/// Maps token syntax to its `TokenKind`, e.g. `tt![::]` or `tt![fn]`.
/// Delimiters are written as char literals, e.g. `tt!['(']`.
/// Usable in both expression and pattern position.
#[macro_export]
macro_rules! tt {
    // Literals, names and builtins
    (ident) => {
        $crate::syntax::token::TokenKind::Ident
    };
    (int_lit) => {
        $crate::syntax::token::TokenKind::Int
    };
    (float_lit) => {
        $crate::syntax::token::TokenKind::Float
    };
    (str_lit) => {
        $crate::syntax::token::TokenKind::Str
    };
    (char_lit) => {
        $crate::syntax::token::TokenKind::Char
    };
    (doc_comment) => {
        $crate::syntax::token::TokenKind::DocComment
    };
    (builtin) => {
        $crate::syntax::token::TokenKind::Builtin
    };

    // Delimiters
    ('(') => {
        $crate::syntax::token::TokenKind::LParen
    };
    (')') => {
        $crate::syntax::token::TokenKind::RParen
    };
    ('[') => {
        $crate::syntax::token::TokenKind::LBracket
    };
    (']') => {
        $crate::syntax::token::TokenKind::RBracket
    };
    ('{') => {
        $crate::syntax::token::TokenKind::LBrace
    };
    ('}') => {
        $crate::syntax::token::TokenKind::RBrace
    };

    // Punctuation
    (,) => {
        $crate::syntax::token::TokenKind::Comma
    };
    (;) => {
        $crate::syntax::token::TokenKind::Semi
    };
    (:) => {
        $crate::syntax::token::TokenKind::Colon
    };
    (::) => {
        $crate::syntax::token::TokenKind::ColonColon
    };
    (.) => {
        $crate::syntax::token::TokenKind::Dot
    };
    (..) => {
        $crate::syntax::token::TokenKind::DotDot
    };
    (..=) => {
        $crate::syntax::token::TokenKind::DotDotEq
    };
    (...) => {
        $crate::syntax::token::TokenKind::DotDotDot
    };
    (..+) => {
        $crate::syntax::token::TokenKind::DotDotPlus
    };
    (..+=) => {
        $crate::syntax::token::TokenKind::DotDotPlusEq
    };
    (->) => {
        $crate::syntax::token::TokenKind::Arrow
    };
    (=>) => {
        $crate::syntax::token::TokenKind::FatArrow
    };
    (?) => {
        $crate::syntax::token::TokenKind::Question
    };
    (?.) => {
        $crate::syntax::token::TokenKind::QuestionDot
    };
    (!) => {
        $crate::syntax::token::TokenKind::Bang
    };
    (#) => {
        $crate::syntax::token::TokenKind::Hash
    };
    (_) => {
        $crate::syntax::token::TokenKind::Underscore
    };

    // Comparison and assignment
    (=) => {
        $crate::syntax::token::TokenKind::Eq
    };
    (==) => {
        $crate::syntax::token::TokenKind::EqEq
    };
    (!=) => {
        $crate::syntax::token::TokenKind::BangEq
    };
    (<) => {
        $crate::syntax::token::TokenKind::Lt
    };
    (<=) => {
        $crate::syntax::token::TokenKind::LtEq
    };
    (>) => {
        $crate::syntax::token::TokenKind::Gt
    };
    (>=) => {
        $crate::syntax::token::TokenKind::GtEq
    };

    // Arithmetic, concatenation and bitwise
    (+) => {
        $crate::syntax::token::TokenKind::Plus
    };
    (++) => {
        $crate::syntax::token::TokenKind::PlusPlus
    };
    (-) => {
        $crate::syntax::token::TokenKind::Minus
    };
    (*) => {
        $crate::syntax::token::TokenKind::Star
    };
    (/) => {
        $crate::syntax::token::TokenKind::Slash
    };
    (%) => {
        $crate::syntax::token::TokenKind::Percent
    };
    (&) => {
        $crate::syntax::token::TokenKind::Amp
    };
    (|) => {
        $crate::syntax::token::TokenKind::Pipe
    };
    (&&) => {
        $crate::syntax::token::TokenKind::AmpAmp
    };
    (||) => {
        $crate::syntax::token::TokenKind::PipePipe
    };
    (^) => {
        $crate::syntax::token::TokenKind::Caret
    };
    (~) => {
        $crate::syntax::token::TokenKind::Tilde
    };
    (<<) => {
        $crate::syntax::token::TokenKind::Shl
    };
    (>>) => {
        $crate::syntax::token::TokenKind::Shr
    };

    // Compound assignment
    (+=) => {
        $crate::syntax::token::TokenKind::PlusEq
    };
    (-=) => {
        $crate::syntax::token::TokenKind::MinusEq
    };
    (*=) => {
        $crate::syntax::token::TokenKind::StarEq
    };
    (/=) => {
        $crate::syntax::token::TokenKind::SlashEq
    };
    (%=) => {
        $crate::syntax::token::TokenKind::PercentEq
    };
    (&=) => {
        $crate::syntax::token::TokenKind::AmpEq
    };
    (|=) => {
        $crate::syntax::token::TokenKind::PipeEq
    };
    (^=) => {
        $crate::syntax::token::TokenKind::CaretEq
    };
    (<<=) => {
        $crate::syntax::token::TokenKind::ShlEq
    };
    (>>=) => {
        $crate::syntax::token::TokenKind::ShrEq
    };

    // Keywords
    (and) => {
        $crate::syntax::token::TokenKind::And
    };
    (as) => {
        $crate::syntax::token::TokenKind::As
    };
    (break) => {
        $crate::syntax::token::TokenKind::Break
    };
    (catch) => {
        $crate::syntax::token::TokenKind::Catch
    };
    (defer) => {
        $crate::syntax::token::TokenKind::Defer
    };
    (comptime) => {
        $crate::syntax::token::TokenKind::Comptime
    };
    (const) => {
        $crate::syntax::token::TokenKind::Const
    };
    (continue) => {
        $crate::syntax::token::TokenKind::Continue
    };
    (else) => {
        $crate::syntax::token::TokenKind::Else
    };
    (enum) => {
        $crate::syntax::token::TokenKind::Enum
    };
    (false) => {
        $crate::syntax::token::TokenKind::False
    };
    (fn) => {
        $crate::syntax::token::TokenKind::Fn
    };
    (for) => {
        $crate::syntax::token::TokenKind::For
    };
    (if) => {
        $crate::syntax::token::TokenKind::If
    };
    (impl) => {
        $crate::syntax::token::TokenKind::Impl
    };
    (in) => {
        $crate::syntax::token::TokenKind::In
    };
    (is) => {
        $crate::syntax::token::TokenKind::Is
    };
    (let) => {
        $crate::syntax::token::TokenKind::Let
    };
    (loop) => {
        $crate::syntax::token::TokenKind::Loop
    };
    (match) => {
        $crate::syntax::token::TokenKind::Match
    };
    (mod) => {
        $crate::syntax::token::TokenKind::Mod
    };
    (mut) => {
        $crate::syntax::token::TokenKind::Mut
    };
    (not) => {
        $crate::syntax::token::TokenKind::Not
    };
    (null) => {
        $crate::syntax::token::TokenKind::Null
    };
    (or) => {
        $crate::syntax::token::TokenKind::Or
    };
    (pub) => {
        $crate::syntax::token::TokenKind::Pub
    };
    (package) => {
        $crate::syntax::token::TokenKind::Package
    };
    (super) => {
        $crate::syntax::token::TokenKind::Super
    };
    (raw) => {
        $crate::syntax::token::TokenKind::Raw
    };
    (return) => {
        $crate::syntax::token::TokenKind::Return
    };
    (Self) => {
        $crate::syntax::token::TokenKind::SelfType
    };
    (static) => {
        $crate::syntax::token::TokenKind::Static
    };
    (struct) => {
        $crate::syntax::token::TokenKind::Struct
    };
    (trait) => {
        $crate::syntax::token::TokenKind::Trait
    };
    (true) => {
        $crate::syntax::token::TokenKind::True
    };
    (try) => {
        $crate::syntax::token::TokenKind::Try
    };
    (type) => {
        $crate::syntax::token::TokenKind::Type
    };
    (union) => {
        $crate::syntax::token::TokenKind::Union
    };
    (unsafe) => {
        $crate::syntax::token::TokenKind::Unsafe
    };
    (use) => {
        $crate::syntax::token::TokenKind::Use
    };
    (var) => {
        $crate::syntax::token::TokenKind::Var
    };
    (where) => {
        $crate::syntax::token::TokenKind::Where
    };
    (while) => {
        $crate::syntax::token::TokenKind::While
    };

    // Special
    (error) => {
        $crate::syntax::token::TokenKind::Error
    };
    (eof) => {
        $crate::syntax::token::TokenKind::Eof
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TokenKind {
    // Literals, names and builtins
    Ident,
    Int,
    Float,
    Str,
    Char,
    DocComment,
    /// `@name`; the span covers the `@` and the name.
    Builtin,

    // Keywords
    Fn,
    Let,
    Var,
    Const,
    Mut,
    Struct,
    Union,
    Enum,
    Trait,
    Impl,
    Type,
    Is,
    Comptime,
    Where,
    If,
    Else,
    Match,
    While,
    For,
    In,
    Loop,
    Break,
    Continue,
    Return,
    As,
    And,
    Or,
    Not,
    True,
    False,
    Null,
    SelfType,
    Pub,
    Use,
    Mod,
    Package,
    Super,
    Unsafe,
    Raw,
    Static,
    Try,
    Catch,
    Defer,
    Underscore,

    // Delimiters
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,

    // Punctuation
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    DotDotEq,
    /// `...`, the spread operator.
    DotDotDot,
    DotDotPlus,
    DotDotPlusEq,
    Arrow,
    FatArrow,
    Question,
    /// `?.`, optional mapping.
    QuestionDot,
    /// `!`, postfix unwrap and the present-value pattern `v!`.
    Bang,
    /// `#`, which opens an attribute `#[...]`.
    Hash,

    // Comparison and assignment
    Eq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,

    // Arithmetic, concatenation and bitwise
    Plus,
    PlusPlus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    /// `&&`, which is no operator: in an operand it is two `&`, and between
    /// operands it is reported, since logic is written `and`.
    AmpAmp,
    /// `||`, which is no operator: in an operand it is an empty closure
    /// parameter list, and between operands it is reported, since logic is
    /// written `or`.
    PipePipe,
    Caret,
    Tilde,
    Shl,
    Shr,

    // Compound assignment
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,

    Error,
    Eof,
}

impl TokenKind {
    pub fn is_keyword(self) -> bool {
        matches!(
            self,
            tt![fn]
                | tt![let]
                | tt![var]
                | tt![const]
                | tt![mut]
                | tt![struct]
                | tt![union]
                | tt![enum]
                | tt![trait]
                | tt![impl]
                | tt![type]
                | tt![is]
                | tt![comptime]
                | tt![where]
                | tt![if]
                | tt![else]
                | tt![match]
                | tt![while]
                | tt![for]
                | tt![in]
                | tt![loop]
                | tt![break]
                | tt![continue]
                | tt![return]
                | tt![as]
                | tt![and]
                | tt![or]
                | tt![not]
                | tt![true]
                | tt![false]
                | tt![null]
                | tt![Self]
                | tt![pub]
                | tt![use]
                | tt![mod]
                | tt![package]
                | tt![super]
                | tt![unsafe]
                | tt![raw]
                | tt![static]
                | tt![try]
                | tt![catch]
                | tt![defer]
        )
    }

    /// Human-readable description used in parser diagnostics.
    pub fn describe(self) -> &'static str {
        match self {
            tt![ident] => "identifier",
            tt![int_lit] => "integer literal",
            tt![float_lit] => "float literal",
            tt![str_lit] => "string literal",
            tt![char_lit] => "character literal",
            tt![doc_comment] => "doc comment",
            tt![builtin] => "builtin",
            tt![fn] => "`fn`",
            tt![let] => "`let`",
            tt![var] => "`var`",
            tt![const] => "`const`",
            tt![mut] => "`mut`",
            tt![struct] => "`struct`",
            tt![union] => "`union`",
            tt![enum] => "`enum`",
            tt![trait] => "`trait`",
            tt![impl] => "`impl`",
            tt![type] => "`type`",
            tt![is] => "`is`",
            tt![comptime] => "`comptime`",
            tt![where] => "`where`",
            tt![if] => "`if`",
            tt![else] => "`else`",
            tt![match] => "`match`",
            tt![while] => "`while`",
            tt![for] => "`for`",
            tt![in] => "`in`",
            tt![loop] => "`loop`",
            tt![break] => "`break`",
            tt![continue] => "`continue`",
            tt![return] => "`return`",
            tt![as] => "`as`",
            tt![and] => "`and`",
            tt![or] => "`or`",
            tt![not] => "`not`",
            tt![true] => "`true`",
            tt![false] => "`false`",
            tt![null] => "`null`",
            tt![Self] => "`Self`",
            tt![pub] => "`pub`",
            tt![use] => "`use`",
            tt![mod] => "`mod`",
            tt![package] => "`package`",
            tt![super] => "`super`",
            tt![unsafe] => "`unsafe`",
            tt![raw] => "`raw`",
            tt![static] => "`static`",
            tt![try] => "`try`",
            tt![catch] => "`catch`",
            tt![defer] => "`defer`",
            tt![_] => "`_`",
            tt!['('] => "`(`",
            tt![')'] => "`)`",
            tt!['['] => "`[`",
            tt![']'] => "`]`",
            tt!['{'] => "`{`",
            tt!['}'] => "`}`",
            tt![,] => "`,`",
            tt![;] => "`;`",
            tt![:] => "`:`",
            tt![::] => "`::`",
            tt![.] => "`.`",
            tt![..] => "`..`",
            tt![..=] => "`..=`",
            tt![...] => "`...`",
            tt![..+] => "`..+`",
            tt![..+=] => "`..+=`",
            tt![->] => "`->`",
            tt![=>] => "`=>`",
            tt![?] => "`?`",
            tt![?.] => "`?.`",
            tt![!] => "`!`",
            tt![#] => "`#`",
            tt![=] => "`=`",
            tt![==] => "`==`",
            tt![!=] => "`!=`",
            tt![<] => "`<`",
            tt![<=] => "`<=`",
            tt![>] => "`>`",
            tt![>=] => "`>=`",
            tt![+] => "`+`",
            tt![++] => "`++`",
            tt![-] => "`-`",
            tt![*] => "`*`",
            tt![/] => "`/`",
            tt![%] => "`%`",
            tt![&] => "`&`",
            tt![|] => "`|`",
            tt![&&] => "`&&`",
            tt![||] => "`||`",
            tt![^] => "`^`",
            tt![~] => "`~`",
            tt![<<] => "`<<`",
            tt![>>] => "`>>`",
            tt![+=] => "`+=`",
            tt![-=] => "`-=`",
            tt![*=] => "`*=`",
            tt![/=] => "`/=`",
            tt![%=] => "`%=`",
            tt![&=] => "`&=`",
            tt![|=] => "`|=`",
            tt![^=] => "`^=`",
            tt![<<=] => "`<<=`",
            tt![>>=] => "`>>=`",
            tt![error] => "invalid token",
            tt![eof] => "end of file",
        }
    }
}

impl std::fmt::Display for TokenKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.describe())
    }
}

/// Returns the keyword kind for `text`, or `None` if it is not a keyword.
/// `self`, `any` and the primitive type names are identifiers.
pub fn keyword(text: &str) -> Option<TokenKind> {
    let kind = match text {
        "fn" => tt![fn],
        "let" => tt![let],
        "var" => tt![var],
        "const" => tt![const],
        "mut" => tt![mut],
        "struct" => tt![struct],
        "union" => tt![union],
        "enum" => tt![enum],
        "trait" => tt![trait],
        "impl" => tt![impl],
        "type" => tt![type],
        "is" => tt![is],
        "comptime" => tt![comptime],
        "where" => tt![where],
        "if" => tt![if],
        "else" => tt![else],
        "match" => tt![match],
        "while" => tt![while],
        "for" => tt![for],
        "in" => tt![in],
        "loop" => tt![loop],
        "break" => tt![break],
        "continue" => tt![continue],
        "return" => tt![return],
        "as" => tt![as],
        "and" => tt![and],
        "or" => tt![or],
        "not" => tt![not],
        "true" => tt![true],
        "false" => tt![false],
        "null" => tt![null],
        "Self" => tt![Self],
        "pub" => tt![pub],
        "use" => tt![use],
        "mod" => tt![mod],
        "package" => tt![package],
        "super" => tt![super],
        "unsafe" => tt![unsafe],
        "raw" => tt![raw],
        "static" => tt![static],
        "try" => tt![try],
        "catch" => tt![catch],
        "defer" => tt![defer],
        _ => return None,
    };
    Some(kind)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl Token {
    /// `&&` as two `&`, for an operand such as `&&x`, a reference to a
    /// reference. Returns `None` for any other token kind.
    pub fn split_first_amp(self) -> Option<(Token, Token)> {
        if self.kind != tt![&&] {
            return None;
        }
        let mid = self.span.start + 1;
        let first = Token {
            kind: tt![&],
            span: Span::new(self.span.start, mid),
        };
        let second = Token { kind: tt![&], span: Span::new(mid, self.span.end) };
        Some((first, second))
    }

    /// Splits a leading `>` off `>>`, `>=`, or `>>=` so the parser can close
    /// an angle-bracket list. Returns `None` for any other token.
    pub fn split_first_gt(self) -> Option<(Token, Token)> {
        let rest = match self.kind {
            tt![>>] => tt![>],
            tt![>=] => tt![=],
            tt![>>=] => tt![>=],
            _ => return None,
        };
        let mid = self.span.start + 1;
        let first = Token {
            kind: tt![>],
            span: Span::new(self.span.start, mid),
        };
        let second = Token { kind: rest, span: Span::new(mid, self.span.end) };
        Some((first, second))
    }

    /// The builtin's name without the leading `@`. Returns `None` for any
    /// other token kind.
    pub fn builtin_name(self, src: &str) -> Option<&str> {
        if self.kind != tt![builtin] {
            return None;
        }
        Some(&src[((self.span.start as usize) + 1)..(self.span.end as usize)])
    }
}

#[cfg(test)]
mod tests {
    use super::{Token, TokenKind, keyword};
    use crate::syntax::span::Span;

    const KEYWORDS: &[(&str, TokenKind)] = &[
        ("fn", tt![fn]),
        ("let", tt![let]),
        ("var", tt![var]),
        ("const", tt![const]),
        ("mut", tt![mut]),
        ("struct", tt![struct]),
        ("union", tt![union]),
        ("enum", tt![enum]),
        ("trait", tt![trait]),
        ("impl", tt![impl]),
        ("type", tt![type]),
        ("is", tt![is]),
        ("comptime", tt![comptime]),
        ("where", tt![where]),
        ("if", tt![if]),
        ("else", tt![else]),
        ("match", tt![match]),
        ("while", tt![while]),
        ("for", tt![for]),
        ("in", tt![in]),
        ("loop", tt![loop]),
        ("break", tt![break]),
        ("continue", tt![continue]),
        ("return", tt![return]),
        ("as", tt![as]),
        ("and", tt![and]),
        ("or", tt![or]),
        ("not", tt![not]),
        ("true", tt![true]),
        ("false", tt![false]),
        ("null", tt![null]),
        ("Self", tt![Self]),
        ("pub", tt![pub]),
        ("use", tt![use]),
        ("mod", tt![mod]),
        ("package", tt![package]),
        ("super", tt![super]),
        ("unsafe", tt![unsafe]),
        ("raw", tt![raw]),
        ("static", tt![static]),
        ("try", tt![try]),
        ("catch", tt![catch]),
        ("defer", tt![defer]),
    ];

    #[test]
    fn tt_macro_maps_syntax_to_kinds() {
        assert_eq!(tt![::], TokenKind::ColonColon);
        assert_eq!(tt![..=], TokenKind::DotDotEq);
        assert_eq!(tt![...], TokenKind::DotDotDot);
        assert_eq!(tt![..+], TokenKind::DotDotPlus);
        assert_eq!(tt![..+=], TokenKind::DotDotPlusEq);
        assert_eq!(tt![>>=], TokenKind::ShrEq);
        assert_eq!(tt!['('], TokenKind::LParen);
        assert_eq!(tt![_], TokenKind::Underscore);
        assert_eq!(tt![Self], TokenKind::SelfType);
        assert_eq!(tt![++], TokenKind::PlusPlus);
        assert_eq!(tt![?.], TokenKind::QuestionDot);
        assert_eq!(tt![!], TokenKind::Bang);
        assert_eq!(tt![!=], TokenKind::BangEq);
        assert_eq!(tt![#], TokenKind::Hash);
        assert_eq!(tt![builtin], TokenKind::Builtin);
        assert_eq!(tt![int_lit], TokenKind::Int);
        assert_eq!(tt![eof], TokenKind::Eof);
    }

    #[test]
    fn every_keyword_round_trips() {
        for &(text, kind) in KEYWORDS {
            assert_eq!(keyword(text), Some(kind), "{text}");
            assert!(kind.is_keyword(), "{text}");
            assert_eq!(kind.describe(), format!("`{text}`"));
        }
    }

    #[test]
    fn non_keywords() {
        for text in [
            "self", "rawness", "statics", "any", "int", "void", "never", "selfish", "_x",
        ] {
            assert_eq!(keyword(text), None, "{text}");
        }
        assert!(!tt![ident].is_keyword());
        assert!(!tt![_].is_keyword());
        assert!(!tt![builtin].is_keyword());
    }

    #[test]
    fn builtin_name_strips_the_at() {
        let src = "x @alloc";
        let token = Token { kind: tt![builtin], span: Span::new(2, 8) };
        assert_eq!(token.builtin_name(src), Some("alloc"));
        let ident = Token { kind: tt![ident], span: Span::new(0, 1) };
        assert_eq!(ident.builtin_name(src), None);
    }
}
