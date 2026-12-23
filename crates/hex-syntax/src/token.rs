//! The kinds of token, the `tt!` macro that names them by their syntax, and
//! the keyword table.

use super::span::Span;

/// Maps token syntax to its `TokenKind`, e.g. `tt![::]` or `tt![fn]`.
/// Delimiters are written as char literals, e.g. `tt!['(']`.
/// Usable in both expression and pattern position.
#[macro_export]
macro_rules! tt {
    // Literals, names and builtins
    (ident) => {
        $crate::token::TokenKind::Ident
    };
    (int_lit) => {
        $crate::token::TokenKind::Int
    };
    (float_lit) => {
        $crate::token::TokenKind::Float
    };
    (str_lit) => {
        $crate::token::TokenKind::Str
    };
    (char_lit) => {
        $crate::token::TokenKind::Char
    };
    (doc_comment) => {
        $crate::token::TokenKind::DocComment
    };
    (origin) => {
        $crate::token::TokenKind::Origin
    };
    (suffixed) => {
        $crate::token::TokenKind::Suffixed
    };
    (builtin) => {
        $crate::token::TokenKind::Builtin
    };

    // Delimiters
    ('(') => {
        $crate::token::TokenKind::LParen
    };
    (')') => {
        $crate::token::TokenKind::RParen
    };
    ('[') => {
        $crate::token::TokenKind::LBracket
    };
    (']') => {
        $crate::token::TokenKind::RBracket
    };
    ('{') => {
        $crate::token::TokenKind::LBrace
    };
    ('}') => {
        $crate::token::TokenKind::RBrace
    };

    // Punctuation
    (,) => {
        $crate::token::TokenKind::Comma
    };
    (;) => {
        $crate::token::TokenKind::Semi
    };
    (:) => {
        $crate::token::TokenKind::Colon
    };
    (::) => {
        $crate::token::TokenKind::ColonColon
    };
    (:=) => {
        $crate::token::TokenKind::ColonEq
    };
    (.) => {
        $crate::token::TokenKind::Dot
    };
    (..) => {
        $crate::token::TokenKind::DotDot
    };
    (..=) => {
        $crate::token::TokenKind::DotDotEq
    };
    (...) => {
        $crate::token::TokenKind::DotDotDot
    };
    (..+) => {
        $crate::token::TokenKind::DotDotPlus
    };
    (..+=) => {
        $crate::token::TokenKind::DotDotPlusEq
    };
    (->) => {
        $crate::token::TokenKind::Arrow
    };
    (=>) => {
        $crate::token::TokenKind::FatArrow
    };
    (?) => {
        $crate::token::TokenKind::Question
    };
    (?.) => {
        $crate::token::TokenKind::QuestionDot
    };
    (!) => {
        $crate::token::TokenKind::Bang
    };
    (#) => {
        $crate::token::TokenKind::Hash
    };
    (_) => {
        $crate::token::TokenKind::Underscore
    };

    // Comparison and assignment
    (=) => {
        $crate::token::TokenKind::Eq
    };
    (==) => {
        $crate::token::TokenKind::EqEq
    };
    (!=) => {
        $crate::token::TokenKind::BangEq
    };
    (<) => {
        $crate::token::TokenKind::Lt
    };
    (<=) => {
        $crate::token::TokenKind::LtEq
    };
    (>) => {
        $crate::token::TokenKind::Gt
    };
    (>=) => {
        $crate::token::TokenKind::GtEq
    };

    // Arithmetic, concatenation and bitwise
    (+) => {
        $crate::token::TokenKind::Plus
    };
    (++) => {
        $crate::token::TokenKind::PlusPlus
    };
    (-) => {
        $crate::token::TokenKind::Minus
    };
    (*) => {
        $crate::token::TokenKind::Star
    };
    (**) => {
        $crate::token::TokenKind::StarStar
    };
    (/) => {
        $crate::token::TokenKind::Slash
    };
    (%) => {
        $crate::token::TokenKind::Percent
    };
    (&) => {
        $crate::token::TokenKind::Amp
    };
    (|) => {
        $crate::token::TokenKind::Pipe
    };
    (&&) => {
        $crate::token::TokenKind::AmpAmp
    };
    (||) => {
        $crate::token::TokenKind::PipePipe
    };
    (^) => {
        $crate::token::TokenKind::Caret
    };
    (~) => {
        $crate::token::TokenKind::Tilde
    };
    (<<) => {
        $crate::token::TokenKind::Shl
    };
    (>>) => {
        $crate::token::TokenKind::Shr
    };

    // Wrapping and saturating arithmetic
    (+%) => {
        $crate::token::TokenKind::PlusWrap
    };
    (-%) => {
        $crate::token::TokenKind::MinusWrap
    };
    (*%) => {
        $crate::token::TokenKind::StarWrap
    };
    (+|) => {
        $crate::token::TokenKind::PlusSat
    };
    (-|) => {
        $crate::token::TokenKind::MinusSat
    };
    (*|) => {
        $crate::token::TokenKind::StarSat
    };
    (<<|) => {
        $crate::token::TokenKind::ShlSat
    };

    // Compound assignment
    (+=) => {
        $crate::token::TokenKind::PlusEq
    };
    (-=) => {
        $crate::token::TokenKind::MinusEq
    };
    (*=) => {
        $crate::token::TokenKind::StarEq
    };
    (/=) => {
        $crate::token::TokenKind::SlashEq
    };
    (%=) => {
        $crate::token::TokenKind::PercentEq
    };
    (&=) => {
        $crate::token::TokenKind::AmpEq
    };
    (|=) => {
        $crate::token::TokenKind::PipeEq
    };
    (^=) => {
        $crate::token::TokenKind::CaretEq
    };
    (<<=) => {
        $crate::token::TokenKind::ShlEq
    };
    (>>=) => {
        $crate::token::TokenKind::ShrEq
    };
    (+%=) => {
        $crate::token::TokenKind::PlusWrapEq
    };
    (-%=) => {
        $crate::token::TokenKind::MinusWrapEq
    };
    (*%=) => {
        $crate::token::TokenKind::StarWrapEq
    };
    (+|=) => {
        $crate::token::TokenKind::PlusSatEq
    };
    (-|=) => {
        $crate::token::TokenKind::MinusSatEq
    };
    (*|=) => {
        $crate::token::TokenKind::StarSatEq
    };
    (<<|=) => {
        $crate::token::TokenKind::ShlSatEq
    };

    // Keywords
    (and) => {
        $crate::token::TokenKind::And
    };
    (as) => {
        $crate::token::TokenKind::As
    };
    (break) => {
        $crate::token::TokenKind::Break
    };
    (catch) => {
        $crate::token::TokenKind::Catch
    };
    (defer) => {
        $crate::token::TokenKind::Defer
    };
    (linear) => {
        $crate::token::TokenKind::Linear
    };
    (move) => {
        $crate::token::TokenKind::Move
    };
    (extern) => {
        $crate::token::TokenKind::Extern
    };
    (notrap) => {
        $crate::token::TokenKind::Notrap
    };
    (errdefer) => {
        $crate::token::TokenKind::Errdefer
    };
    (asm) => {
        $crate::token::TokenKind::Asm
    };
    (comptime) => {
        $crate::token::TokenKind::Comptime
    };
    (const) => {
        $crate::token::TokenKind::Const
    };
    (continue) => {
        $crate::token::TokenKind::Continue
    };
    (else) => {
        $crate::token::TokenKind::Else
    };
    (enum) => {
        $crate::token::TokenKind::Enum
    };
    (false) => {
        $crate::token::TokenKind::False
    };
    (fn) => {
        $crate::token::TokenKind::Fn
    };
    (for) => {
        $crate::token::TokenKind::For
    };
    (if) => {
        $crate::token::TokenKind::If
    };
    (impl) => {
        $crate::token::TokenKind::Impl
    };
    (in) => {
        $crate::token::TokenKind::In
    };
    (is) => {
        $crate::token::TokenKind::Is
    };
    (loop) => {
        $crate::token::TokenKind::Loop
    };
    (match) => {
        $crate::token::TokenKind::Match
    };
    (mod) => {
        $crate::token::TokenKind::Mod
    };
    (mut) => {
        $crate::token::TokenKind::Mut
    };
    (not) => {
        $crate::token::TokenKind::Not
    };
    (null) => {
        $crate::token::TokenKind::Null
    };
    (or) => {
        $crate::token::TokenKind::Or
    };
    (pub) => {
        $crate::token::TokenKind::Pub
    };
    (package) => {
        $crate::token::TokenKind::Package
    };
    (super) => {
        $crate::token::TokenKind::Super
    };
    (return) => {
        $crate::token::TokenKind::Return
    };
    (Self) => {
        $crate::token::TokenKind::SelfType
    };
    (static) => {
        $crate::token::TokenKind::Static
    };
    (struct) => {
        $crate::token::TokenKind::Struct
    };
    (trait) => {
        $crate::token::TokenKind::Trait
    };
    (true) => {
        $crate::token::TokenKind::True
    };
    (try) => {
        $crate::token::TokenKind::Try
    };
    (type) => {
        $crate::token::TokenKind::Type
    };
    (union) => {
        $crate::token::TokenKind::Union
    };
    (unsafe) => {
        $crate::token::TokenKind::Unsafe
    };
    (use) => {
        $crate::token::TokenKind::Use
    };
    (where) => {
        $crate::token::TokenKind::Where
    };
    (while) => {
        $crate::token::TokenKind::While
    };

    // Special
    (error) => {
        $crate::token::TokenKind::Error
    };
    (eof) => {
        $crate::token::TokenKind::Eof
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
    /// `'o`, an origin name; the span covers the quote and the name.
    Origin,
    /// A number followed directly by identifier characters, such as `4s`. It
    /// is an error everywhere but in the vector arrangement of an assembly
    /// operand, as in `v0.4s`, so the parser is what reports it.
    Suffixed,

    // Keywords
    Fn,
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
    Static,
    Try,
    Catch,
    Defer,
    Linear,
    Move,
    Extern,
    Notrap,
    Errdefer,
    Asm,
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
    /// `:=`, which declares.
    ColonEq,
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
    StarStar,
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

    // Wrapping (`+%`) and saturating (`+|`) arithmetic
    PlusWrap,
    MinusWrap,
    StarWrap,
    PlusSat,
    MinusSat,
    StarSat,
    ShlSat,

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
    PlusWrapEq,
    MinusWrapEq,
    StarWrapEq,
    PlusSatEq,
    MinusSatEq,
    StarSatEq,
    ShlSatEq,

    Error,
    Eof,
}

impl TokenKind {
    pub fn is_keyword(self) -> bool {
        matches!(
            self,
            tt![fn]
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
                | tt![static]
                | tt![try]
                | tt![catch]
                | tt![defer]
                | tt![linear]
                | tt![move]
                | tt![extern]
                | tt![notrap]
                | tt![errdefer]
                | tt![asm]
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
            tt![origin] => "origin name",
            tt![suffixed] => "number with a suffix",
            tt![fn] => "`fn`",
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
            tt![static] => "`static`",
            tt![try] => "`try`",
            tt![catch] => "`catch`",
            tt![defer] => "`defer`",
            tt![linear] => "`linear`",
            tt![move] => "`move`",
            tt![extern] => "`extern`",
            tt![notrap] => "`notrap`",
            tt![errdefer] => "`errdefer`",
            tt![asm] => "`asm`",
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
            tt![:=] => "`:=`",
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
            tt![**] => "`**`",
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
            tt![+%] => "`+%`",
            tt![-%] => "`-%`",
            tt![*%] => "`*%`",
            tt![+|] => "`+|`",
            tt![-|] => "`-|`",
            tt![*|] => "`*|`",
            tt![<<|] => "`<<|`",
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
            tt![+%=] => "`+%=`",
            tt![-%=] => "`-%=`",
            tt![*%=] => "`*%=`",
            tt![+|=] => "`+|=`",
            tt![-|=] => "`-|=`",
            tt![*|=] => "`*|=`",
            tt![<<|=] => "`<<|=`",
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
        "static" => tt![static],
        "try" => tt![try],
        "catch" => tt![catch],
        "defer" => tt![defer],
        "linear" => tt![linear],
        "move" => tt![move],
        "extern" => tt![extern],
        "notrap" => tt![notrap],
        "errdefer" => tt![errdefer],
        "asm" => tt![asm],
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

    /// Splits the first `*` off a `**`, which is two of them where an
    /// expression starts. Returns `None` for any other token.
    pub fn split_first_star(self) -> Option<(Token, Token)> {
        if self.kind != tt![**] {
            return None;
        }
        let mid = self.span.start + 1;
        let first = Token {
            kind: tt![*],
            span: Span::new(self.span.start, mid),
        };
        let second = Token { kind: tt![*], span: Span::new(mid, self.span.end) };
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
    use crate::span::Span;

    const KEYWORDS: &[(&str, TokenKind)] = &[
        ("fn", tt![fn]),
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
        ("static", tt![static]),
        ("try", tt![try]),
        ("catch", tt![catch]),
        ("defer", tt![defer]),
        ("linear", tt![linear]),
        ("move", tt![move]),
        ("extern", tt![extern]),
        ("notrap", tt![notrap]),
        ("errdefer", tt![errdefer]),
        ("asm", tt![asm]),
    ];

    #[test]
    fn tt_macro_maps_syntax_to_kinds() {
        assert_eq!(tt![::], TokenKind::ColonColon);
        assert_eq!(tt![:=], TokenKind::ColonEq);
        assert_eq!(tt![+%], TokenKind::PlusWrap);
        assert_eq!(tt![<<|=], TokenKind::ShlSatEq);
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
            "let", "var", "origin", "self", "rawness", "statics", "any", "int", "void", "never", "selfish", "_x",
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
