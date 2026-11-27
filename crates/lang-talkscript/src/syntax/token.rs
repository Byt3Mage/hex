use super::span::Span;

/// Maps token syntax to its `TokenKind`, e.g. `tt![::]` or `tt![fn]`.
/// Delimiters are written as char literals, e.g. `tt!['(']`.
/// Usable in both expression and pattern position.
#[macro_export]
macro_rules! tt {
    // Literals and names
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
    (->) => {
        $crate::syntax::token::TokenKind::Arrow
    };
    (=>) => {
        $crate::syntax::token::TokenKind::FatArrow
    };
    (?) => {
        $crate::syntax::token::TokenKind::Question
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

    // Arithmetic and bitwise
    (+) => {
        $crate::syntax::token::TokenKind::Plus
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
    (return) => {
        $crate::syntax::token::TokenKind::Return
    };
    (self) => {
        $crate::syntax::token::TokenKind::SelfValue
    };
    (Self) => {
        $crate::syntax::token::TokenKind::SelfType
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
    (type) => {
        $crate::syntax::token::TokenKind::Type
    };
    (union) => {
        $crate::syntax::token::TokenKind::Union
    };
    (use) => {
        $crate::syntax::token::TokenKind::Use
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
pub enum TokenKind {
    // Literals and names
    Ident,
    Int,
    Float,
    Str,
    Char,
    DocComment,

    // Keywords
    Fn,
    Let,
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
    SelfValue,
    SelfType,
    Pub,
    Use,
    Mod,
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
    Arrow,
    FatArrow,
    Question,

    // Comparison and assignment
    Eq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,

    // Arithmetic and bitwise
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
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
                | tt![self]
                | tt![Self]
                | tt![pub]
                | tt![use]
                | tt![mod]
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
            tt![fn] => "`fn`",
            tt![let] => "`let`",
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
            tt![self] => "`self`",
            tt![Self] => "`Self`",
            tt![pub] => "`pub`",
            tt![use] => "`use`",
            tt![mod] => "`mod`",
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
            tt![->] => "`->`",
            tt![=>] => "`=>`",
            tt![?] => "`?`",
            tt![=] => "`=`",
            tt![==] => "`==`",
            tt![!=] => "`!=`",
            tt![<] => "`<`",
            tt![<=] => "`<=`",
            tt![>] => "`>`",
            tt![>=] => "`>=`",
            tt![+] => "`+`",
            tt![-] => "`-`",
            tt![*] => "`*`",
            tt![/] => "`/`",
            tt![%] => "`%`",
            tt![&] => "`&`",
            tt![|] => "`|`",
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
pub fn keyword(text: &str) -> Option<TokenKind> {
    let kind = match text {
        "fn" => tt![fn],
        "let" => tt![let],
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
        "self" => tt![self],
        "Self" => tt![Self],
        "pub" => tt![pub],
        "use" => tt![use],
        "mod" => tt![mod],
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
}

#[cfg(test)]
mod tests {
    use super::{TokenKind, keyword};

    #[test]
    fn tt_macro_maps_syntax_to_kinds() {
        assert_eq!(tt![::], TokenKind::ColonColon);
        assert_eq!(tt![..=], TokenKind::DotDotEq);
        assert_eq!(tt![>>=], TokenKind::ShrEq);
        assert_eq!(tt!['('], TokenKind::LParen);
        assert_eq!(tt![_], TokenKind::Underscore);
        assert_eq!(tt![self], TokenKind::SelfValue);
        assert_eq!(tt![Self], TokenKind::SelfType);
        assert_eq!(tt![is], TokenKind::Is);
        assert_eq!(tt![int_lit], TokenKind::Int);
        assert_eq!(tt![eof], TokenKind::Eof);
    }

    #[test]
    fn keywords_round_trip() {
        assert_eq!(keyword("comptime"), Some(tt![comptime]));
        assert_eq!(keyword("Self"), Some(tt![Self]));
        assert_eq!(keyword("selfish"), None);
        assert!(tt![where].is_keyword());
        assert!(!tt![ident].is_keyword());
    }
}
