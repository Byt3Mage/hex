# Hexlang Language Definition

Dec 24, 2026

## 1. Introduction

Hexlang is a statically typed, memory-safe systems language for kernels, firmware, servers, command-line tools, compilers, libraries, and games. It compiles to native code and manages memory through ownership and statically checked borrows, with no garbage collector. This document defines the language: its lexical structure, grammar, static semantics, dynamic semantics, and memory model. It is the single source of truth. Where the compiler disagrees with it, the compiler is wrong. The libraries `core` and `base` have a reference of their own, Hexlang Core Library.

### 1.1 Design in brief

- **Every value has one owner.** Using a value moves it, unless its type is `Copy`, and `Drop` runs when its owner goes away (chapter 10).
- **Checked borrows.** `&T` and `&mut T` are plain addresses. A signature says what a result borrows from by naming a parameter, as in `&'xs T`, and the borrow checker proves every reference valid at compile time. There is no garbage collector and no run-time check behind a reference.
- **Two ways to build a type.** Structs and unions. A union is declared, built, and matched like a struct with exactly one field present. Optionals and errors are unions: `?T` is `Option(T)`, and `T!E` is `Result(T, E)`.
- **Types are compile-time values,** written with the expression grammar. Generic and compile-time parameters are one concept, and compile-time code is ordinary Hexlang with reflection.
- **Traits say what generic code may assume,** for static and dynamic calls alike. A generic body is checked once, against its bounds.
- **Checked arithmetic and bounds.** Every failed run-time check traps deterministically with a numbered code, in every build (chapter 13).
- **Threads without data races.** `Send` and `Sync` keep safe code free of data races (section 10.24).

### 1.2 Notation

- Grammar rules use EBNF: `=` defines a rule, `|` separates alternatives, `[ x ]` is optional, `{ x }` repeats zero or more times, `( )` groups, and `'text'` is a literal token. Rule names are `snake_case`; token classes are `UPPER_CASE`.
- `T`, `U` stand for types; `N`, `M` for compile-time integers; `e` for expressions; `p` for patterns.
- Code is written in `monospace`. A sentence with **must** states a rule the compiler enforces; violating it is a compile error unless the text says it traps.
- Samples name items of `base` and `std`, such as `List` and `String`, as a file does that brings them into scope with `use` (4.1.8).
- **Rule ids.** Each rule carries an id in brackets, such as [9.3.4]: its section, then its place in the section, with 0 for a chapter's opening text. Ids follow the document as it stands: a new rule takes the next free number of its section, and when a section is rewritten its rules are numbered afresh, so an id names a rule only in the current version. Text without an id explains or gives an example; it states no rule of its own.
- **Well-formed programs.** A program is well-formed when it breaks no rule this document states as an error. The compiler accepts every well-formed program within the limits of section 12.5, and rejects a program only for breaking such a rule. A well-formed program can fail only by trapping (section 12.1), by a logic error, or by undefined behaviour in `unsafe` code (section 10.21) or in foreign functions (section 10.22).

### 1.3 Terms

| Term | Meaning |
| --- | --- |
| package | A root source file and its tree of modules; the unit of compilation |
| `core` | The package built into the compiler that declares the prelude, the core traits and the containers |
| place | A location that holds a value: a local, a field, an element, or anything reached through a reference |
| comptime | Evaluated at compile time |
| instantiation | A generic item with all its parameters given concrete arguments |
| trap | A run-time check failing; it ends the program at that point (section 10.23) |
| success value | The `some` of an `Option` or the `ok` of a `Result` (section 5.7) |

## 2. Lexical structure

[2.0.1] A source file is UTF-8 text with the extension `.hxl`. It is split into tokens in full before parsing. Whitespace separates tokens and is otherwise insignificant.

### 2.1 Comments

- [2.1.1] `// text` runs to the end of the line.
- [2.1.2] `/* text */` is a block comment, and block comments nest.
- [2.1.3] `/// text` is a doc comment. It belongs to the next item, field or variant, and placing it anywhere else is an error. Four or more slashes make a plain comment.

### 2.2 Identifiers and keywords

[2.2.1] An identifier matches `[A-Za-z_][A-Za-z0-9_]*`, except that `_` alone is the wildcard token and keywords are reserved everywhere.

```
fn const mut struct union enum trait impl type is comptime where
if else match while for in loop break continue return as and or not
true false Self pub use mod package super unsafe static try catch defer
errdefer move extern asm own
```

[2.2.2] `raw` is a keyword only directly before `union`, as in `raw union`; anywhere else it is an ordinary identifier, so `core` can declare `@raw` (7.7.27). `enum` is reserved only so that the parser can say to write `union` (5.3.2). `static` declares a static item (section 10.18). `own` is a keyword that follows `*`, as in `*own T` (10.20.7). `any`, `some`, and `simd` are names of the prelude, not keywords.

[2.2.3] **Origin names.** `'` followed by an identifier is an origin name, the token `ORIGIN`, as `'o` and `'static` (section 10.8). When a `'` follows a single character, as in `'a'`, the three are a character literal instead. `'static` is the origin of static data. Every other origin name is that of a parameter, as `'xs` for a parameter `xs` (10.8.2), or an origin parameter (section 10.9).

### 2.3 Literals

| Kind | Forms | Notes |
| --- | --- | --- |
| [2.3.1] Integer | `42`, `1_000`, `0xFF`, `0o17`, `0b1010` | Underscores may separate digits. The value must be at most `u64::MAX`, `18446744073709551615`. |
| [2.3.2] Float | `1.5`, `2.0e10`, `1e10`, `2.5E-3`, `1_000.25` | A `.` must be followed by a digit, so `1.` is not a float. |
| [2.3.3] String | `"text"` | Type `&str`. |
| [2.3.4] Char | `'a'` | Type `char`, one Unicode scalar value. |
| [2.3.5] Bool | `true`, `false` |  |

- [2.3.7] **Escapes** in strings and chars: `\n \r \t \0 \\ \' \"`, `\xHH` (exactly two hex digits, at most `0x7F`), and `\u{H…}` (one to six hex digits, a Unicode scalar value).
- [2.3.8] **Suffixes.** The name of a number type written directly after a number gives its type: `5u3`, `0xFFu8`, `1_000i64`, `2.0f32`. An integer may take the name of any integer type. A decimal number may take that of a float type, which makes it a float, so `2f32` is `2.0f32`; one with a `.` or an exponent takes no other. The digits of a `0x`, `0o`, or `0b` number are read first, and it takes no float suffix, so `0x1f32` is a hexadecimal number without a suffix. Any other identifier characters directly after a number are an error, except after the `.` of a vector arrangement in assembly, as in `v0.4s` (14.8.3).
- [2.3.9] **Untyped numbers.** Integer and float literals without a suffix have no type until inference gives them one (section 9.3).
- [2.3.10] **Tuple fields.** Digits right after `.` or `?.` are a field index, so `t.0.1` is two field accesses.
- [2.3.11] **C strings.** `c` directly before a string literal, as in `c"main"`, makes it a `&'static CStr` (10.22.10): the same text and escapes, followed by a zero byte. A zero byte inside the text is an error.
- [2.3.12] **Bytes.** `b` directly before a character literal, as in `b'a'`, makes it an integer literal with the suffix `u8`, whose value is that of the character, so `b'a'` is `97u8` and may stand wherever that may, patterns included. The character must be an ASCII one, at most `0x7F`.

### 2.4 Operators and punctuation

```
( ) [ ] { } , ; : := :: . .. ..= ..+ ..+= => ? ?. ! _ # @name
= == != < <= > >= + ++ - * ** / % & | ^ ~ << >> +% -% *% +| -| *| <<|
+= -= *= /= %= &= |= ^= <<= >>= +%= -%= *%= +|= -|= *|= <<|=
```

- [2.4.1] `@name` is one token: the name of a builtin (section 7.7) or of a macro (section 7.10). `$` is one, which only a `quote` has (7.10.6).
- [2.4.2] `#[` begins an attribute list, and `#![` a module attribute list (4.6.1).
- [2.4.3] Inside an angle-bracket list, the parser splits `>>`, `>=` and `>>=` so that `>` can close it.
- [2.4.4] `->` is lexed only so the parser can report that return types are written `: R`.
- [2.4.5] There are no `&&`, `||` or prefix `!` operators; logic uses the words `and`, `or` and `not`. `&&` and `||` are each one token, and between operands each is an error that names the word to use. In an operand, `&&` is two `&`, so `&&x` is a reference to a reference, and `||` is a closure's empty parameter list. A bitwise `&` of a reference keeps its space, as in `a & &b`.

[2.4.6] `...` is one token. It spreads a tuple (9.8.5, 9.9.4) and gives the fields a struct literal does not name (9.9.6).

[2.4.7] `+%`, `-%`, `*%`, `+|`, `-|`, `*|`, and `<<|` are one token each, taken by the longest match, so a closure written right after `+`, `-`, `*`, or `<<` needs a space: `a + |x| x`. The operators are defined in section 13.2.

[2.4.8] `**` separates the value and the count of an array repeat, `[e ** N]` (9.9.5). Where an expression starts it is two `*`, so `**p` dereferences twice. Between operands anywhere else it is an error that suggests `a * (*b)`.

## 3. Grammar

[3.0.1] The grammar below is the complete syntax. Types have no grammar of their own: a type is an expression evaluated at compile time (section 5), so `type` below is a `range_expr`. Every comma-separated list may end with a trailing comma.

### 3.1 Items

```
file          = { inner_attrs } { item | comptime_block } .
inner_attrs   = '#' '!' '[' attr { ',' attr } ']' .
item          = { DOC } { attrs | user_attrs | macro_call } [ vis ] item_body
              | macro_call ';' .
attrs         = '#' '[' attr { ',' attr } ']' .
attr          = IDENT [ '(' [ attr_arg { ',' attr_arg } ] ')' ] | 'unsafe' '(' attr ')' .
attr_arg      = path [ '(' expr ')' ] | literal .
user_attrs    = '[' '[' [ expr { ',' expr } ] ']' ']' .
vis           = 'pub' [ '(' ( 'super' | 'package' ) ')' ] .
item_body     = fn_decl | const_decl | struct_decl | union_decl
              | trait_decl | impl_decl | use_decl | mod_decl | static_decl | foreign_type
              | foreign_block .
comptime_block = 'comptime' block .

fn_decl       = fn_quals 'fn' IDENT [ generic_params ] '(' [ param { ',' param } ] ')'
                [ ':' ret_type ] [ where_clause ] ( block | ';' ) .
fn_quals      = [ 'unsafe' ] [ 'extern' STRING ] .
generic_params = '<' [ generic_param { ',' generic_param } ] '>' .
generic_param = IDENT [ ':' range_expr ] | ORIGIN [ ':' origin ] .
param         = { user_attrs } [ 'comptime' ] pattern_single ':' type .
type_params   = '(' [ type_param { ',' type_param } ] ')' .
type_param    = IDENT ':' type | ORIGIN [ ':' origin ] .
where_clause  = 'where' where_item { ',' where_item } .
where_item    = expr_ns [ ':' range_expr_ns ] | origin ':' origin .

struct_decl   = 'struct' [ '(' type ')' ] IDENT [ type_params ] [ where_clause ] field_decls .
union_decl    = ( 'union' [ '(' type ')' ] | 'raw' 'union' ) IDENT [ type_params ]
                [ where_clause ] field_decls .
field_decls   = '{' { field_decl ( ',' | before '}' ) | comptime_block [ ',' ] } '}' .
field_decl    = { DOC } { user_attrs } [ vis ] ( IDENT ':' type | IDENT [ '=' expr ] | '_' | type ) .

trait_decl    = [ 'unsafe' ] 'trait' IDENT [ type_params ] [ 'is' prefix_expr_ns ] [ where_clause ]
                members .
impl_decl     = [ 'unsafe' ] 'impl' [ generic_params ] prefix_expr_ns [ 'for' prefix_expr_ns ]
                [ where_clause ] members .
members       = '{' { member | ';' } '}' .
member        = { DOC } { attrs | user_attrs } [ vis ] ( fn_decl | const_decl ) .
const_decl    = 'const' IDENT [ type_params ] [ ':' type ] [ '=' expr ] ';' .
static_decl   = 'static' IDENT ':' type '=' expr ';' .
foreign_type  = 'extern' 'struct' IDENT ';' .
foreign_block = 'extern' STRING '{' { foreign_item } '}' .
foreign_item  = { DOC } { attrs | user_attrs } [ vis ] ( foreign_fn | 'static' IDENT ':' type ';' ) .
foreign_fn    = 'fn' IDENT [ generic_params ] '(' [ foreign_params ] ')'
                [ ':' ret_type ] ';' .
foreign_params = param { ',' param } [ ',' [ '...' ] ] .

use_decl      = 'use' path_head use_tail ';' .
path_head     = IDENT | 'package' | 'super' { '::' 'super' } .
use_tail      = { '::' IDENT } ( [ 'as' IDENT ] | '::' '{' [ use_group { ',' use_group } ] '}' ) .
use_group     = IDENT use_tail .
mod_decl      = 'mod' IDENT '{' { inner_attrs } { item | comptime_block } '}' .
```

Restrictions the parser enforces on top of these rules:

- [3.1.1] A `field_decl` that is a bare `IDENT` appears only in unions, where its type is `void`. A value after it, `= expr`, is allowed only in a named tagged union (5.3.2). A `_` is allowed only as the last entry of a named tagged union whose variants are all `void` (5.3.8). A positional field (a bare `type`) appears only in structs. One struct must not mix named and positional fields.
- [3.1.2] A function body may be `;` only in a trait and on an intrinsic or a builtin of core (4.6.4, 4.6.5), which is checked after parsing. A `const_decl` may omit `= expr` only in a trait. A `const_decl` with `type_params` that are not all origins must have both `: type` and `= expr`, and must not be a member. A `decl_stmt` or a `comptime_decl` must not appear at module level, and a `mut` in the pattern of a `comptime_decl` is an error.
- [3.1.3] A parameter of a `fn` must have a type. A `comptime` parameter must not contain a `mut` binding. A `field_list` after a type appears only in the type of a parameter (10.12.1).
- [3.1.4] A `macro_call` with a `;` after it is an item of its own, among the items of a file, a module, an impl, or a trait. One without a `;` belongs to the declaration after it, whether or not a `source` ends it.

### 3.2 Blocks and statements

```
block         = '{' { statement } [ expr ] '}' .
statement     = ';' | item | decl_stmt | comptime_decl | defer_stmt | asm_stmt | block_like [ ';' ] | expr ';' .
defer_stmt    = ( 'defer' | 'errdefer' [ '|' pattern_single '|' ] ) ( block | expr ';' ) .
decl_stmt     = [ 'mut' ] pattern ( ':' type [ '=' expr [ 'else' block ] ]
                                | ':=' expr [ 'else' block ] ) ';' .
comptime_decl = 'comptime' pattern ( ':' type '=' expr | ':=' expr ) ';' .
block_like    = block | 'unsafe' block | if_expr | match_expr | loop_expr
              | 'comptime' ( if_expr | match_expr | loop_expr | block ) .
asm_stmt      = 'asm' IDENT [ '[' asm_bind { ',' asm_bind } ']' ] '{' { asm_item } '}' .
asm_bind      = IDENT ':' ( '_' | [ 'mut' ] expr ) .
asm_item      = IDENT ':' | mnemonic { asm_token } ';' .
mnemonic      = ( IDENT | any keyword ) { '.' ( IDENT | any keyword | INT ) }, with no space between the parts .
asm_token     = any token but ';', with brackets and braces balanced .
```

[3.2.1] The last expression of a block, with no `;` after it, is the block's value. A statement that starts with a `block_like` expression ends at its closing brace, so `if a { b } - 1` is two statements.

[3.2.2] The tokens of an `asm_item` are split into operands and parsed by the block’s instruction set (14.8.3).

### 3.3 Expressions

[3.3.1] Each rule below binds tighter than the one above it.

```
expr          = range_expr [ ( '=' | COMPOUND_OP ) expr ] .
range_expr    = ( '..' | '..=' ) [ or_expr ]
              | or_expr [ ( '..' | '..=' ) [ or_expr ] | ( '..+' | '..+=' ) or_expr ] .
or_expr       = and_expr { 'or' and_expr | 'catch' [ '|' pattern_single '|' ] and_expr } .
and_expr      = not_expr { 'and' not_expr } .
not_expr      = 'not' not_expr | cmp_expr .
cmp_expr      = bitor_expr [ ( '==' | '!=' | '<' | '<=' | '>' | '>=' ) bitor_expr | 'is' set ] .
set           = set_part { '|' set_part } .
set_part      = '..' bitxor_expr | '..=' bitxor_expr
              | bitxor_expr [ '..' [ bitxor_expr ] | '..=' bitxor_expr ] .
bitor_expr    = bitxor_expr { '|' bitxor_expr } .
bitxor_expr   = bitand_expr { '^' bitand_expr } .
bitand_expr   = shift_expr { '&' shift_expr } .
shift_expr    = add_expr { ( '<<' | '>>' | '<<|' ) add_expr } .
add_expr      = mul_expr { ( '+' | '-' | '++' | '+%' | '-%' | '+|' | '-|' ) mul_expr } .
mul_expr      = cast_expr { ( '*' | '/' | '%' | '*%' | '*|' ) cast_expr } .
cast_expr     = result_expr { 'as' result_expr } .
result_expr   = prefix_expr [ '!' prefix_expr ] .
prefix_expr   = ( '-' | '~' | '?' | '*' [ 'mut' | 'own' ] | ( '&' | '&&' ) [ 'mut' ] [ origin ]
                | 'try' | 'comptime' ) prefix_expr
              | postfix_expr .
postfix_expr  = primary { postfix } .
postfix       = '(' args ')' | '<' args '>' '(' args ')' | '<' args '>' | '[' expr ']'
              | '.' field_name | '?.' field_name | '::' ( IDENT | 'super' ) | '::' field_list | lit_body .
field_name    = IDENT | INT .
field_list    = '{' field_path { ',' field_path } '}' .
field_path    = field_name { '.' field_name } .
args          = [ arg { ',' arg } ] .
arg           = [ '...' ] expr | origin .
lit_body      = '{' [ field_init { ',' field_init } ] '}' .
field_init    = IDENT ':' expr | '...' [ expr ] | expr .

primary       = literal | IDENT | 'Self' | 'package' | 'super' | '(' expr ')' | block | 'unsafe' block
              | '[' ']' | '[' expr ';' expr ']' | '[' expr '**' expr ']' | '[' expr { ',' expr } ']'
              | '.' lit_body | '.' IDENT
              | if_expr | match_expr | loop_expr | closure
              | 'return' [ expr ] | 'break' [ ':' IDENT ] [ expr ] | 'continue' [ ':' IDENT ]
              | macro_call | 'quote' source
              | [ 'mut' | 'move' ] fn_quals 'fn' '(' [ fn_type_param { ',' fn_type_param } ] ')'
                [ ':' result_expr ]
              | 'struct' field_decls | 'union' field_decls
              | 'type' [ '(' args ')' ] .
literal       = INT | FLOAT | STRING | C_STRING | CHAR | 'true' | 'false' .

macro_call    = BUILTIN { '::' IDENT } ( '(' args ')' [ source ] | source ) .
source        = '{' { TOKEN } '}' .

if_expr       = 'if' condition block [ 'else' ( if_expr | block ) ] .
condition     = cond_part { ',' cond_part } .
cond_part     = [ 'mut' ] pattern ':=' expr_ns | expr_ns .
match_expr    = 'match' expr_ns '{' { match_arm } '}' .
match_arm     = pattern [ 'if' expr ] '=>' ( block_like [ ',' ] | expr ( ',' | before '}' ) ) .
loop_expr     = [ IDENT ':' ] ( 'while' condition block | 'for' pattern 'in' expr_ns block | 'loop' block ) .
closure       = [ 'move' ] ( '||' | '|' [ closure_param { ',' closure_param } ] '|' ) ( ':' ret_type block | expr ) .
closure_param = [ 'comptime' ] pattern_single [ ':' result_expr ] .
ret_type      = result_expr_ns [ 'is' set_ns ] .
fn_type_param = [ IDENT ':' ] type .
origin        = ORIGIN { '.' field_name } .
```

[3.3.2] `type` is `range_expr`. `expr_ns`, `range_expr_ns`, `result_expr_ns`, `prefix_expr_ns`, and `set_ns` are the same rules with struct literals turned off (below). `mut` and `move` come before a `fn` type only in the arguments of `type(…)` and `any(…)` (6.5.5).

### 3.4 Patterns

```
pattern       = pattern_single { '|' pattern_single } .
pattern_single = pattern_atom { '!' } .
pattern_atom  = '_' | 'mut' IDENT | 'comptime' IDENT | '(' pattern ')'
              | '.' IDENT | '.' pat_body
              | path [ pat_body | range_tail ]
              | lit_pat [ range_tail ]
              | ( '..' | '..=' ) bound
              | '[' [ elem_pat { ',' elem_pat } ] ']' .
elem_pat      = pattern | '..' [ [ 'mut' ] IDENT ] .
path          = ( IDENT | 'Self' | 'package' | 'super' ) { '::' ( IDENT | 'super' ) } .
pat_body      = '{' [ field_pat { ',' field_pat } ] [ [ ',' ] '..' ] '}' .
field_pat     = [ 'comptime' ] IDENT ':' pattern | pattern .
lit_pat       = literal | '-' ( INT | FLOAT ) .
range_tail    = '..' [ bound ] | '..=' bound .
bound         = path | lit_pat .
```

[3.4.1] A `path` of one `IDENT` is a binding, a constant, or a type; name resolution decides which (section 4.4). `comptime` appears in a pattern only as 9.12.16 allows.

[3.4.2] In the brackets of an array pattern, a `..` before a name is the rest, so `[..n]` binds `n`, while `[..=n]` and `[..5]` have a range.

### 3.5 Disambiguation

- [3.5.1] **Struct literals in conditions.** In the condition of `if` and `while`, the scrutinee of `match`, the iterable of `for`, a `where`, an impl head, a trait's supertraits, and the return type of a function or closure, `{` never starts a struct literal, so `if x == Foo { … }` parses the braces as the body. Parenthesize to write a literal there.
- [3.5.2] **Struct literal heads.** `lit_body` as a postfix follows only a name, a path, `Self`, or a call of a name or path, as in `Grid(f32, 8) { … }`.
- [3.5.3] **Explicit inference.** After a name, path or field, `<` is first tried as `<args>` followed by `(`, a call with explicit inference arguments. After a name or path only, `<args>` is also explicit arguments of a function value when the token after the `>` is one that ends or continues an expression and never starts one: `)`, `]`, `}`, `;`, `,`, `==`, `!=`, or the end of the input, as in `f := pick<i32>;` and `apply(size<i32>)`. Otherwise `<` is a comparison. No program is lost: comparisons do not chain (3.5.4), so `a < b > c` is already an error, and in a list such as `g(a < b, c > d)` the token after the `>` starts an expression, so both are comparisons. A `.`, `&`, `[` or `-` may start one too (`.red`, `&x`, `[1]`, `-1`), so none of them makes `<args>` explicit arguments.
- [3.5.4] **Comparisons do not chain.** `a < b < c` is an error; parenthesize.
- [3.5.5] **`return` and `break`** take a value whenever the next token can start an expression.
- [3.5.6] **Prefix operators** bind tighter than `as`: `-x as T` is `(-x) as T`. Type operators are prefix operators too: `&?T` is a reference to an optional, `?&T` an optional reference.
- [3.5.7] **`!` before `=`.** The lexer reads `!=` greedily, so an arm for a present value has a space after its `!`: `v! => v`.
- [3.5.8] **Values that do not exist.** `()` is not a value (the void value is `{}`) and `_` is only a pattern.
- [3.5.9] **Match arms.** An arm whose body is a `block_like` expression (a block, `unsafe` block, `if`, `match`, loop or `comptime` form) needs no `,`, and that body ends at its closing brace, as a statement's does (3.2.1). Any other body needs a `,` unless its arm is the last. A call with `@` is never block-like, even one with a `source` after it or one that gives a block, so it needs its `,`, and its `;` as a statement. A closure with a return type must have a block body.
- [3.5.10] **Origins after `&`.** An `ORIGIN` directly after `&` or `&mut` is the origin of a reference type, and each `.name` directly after it is part of its field path, since no type starts with `.name`: `&mut 'w.players Player` is a reference to a `Player` with the origin `'w.players`.
- [3.5.11] **Pointer types.** `*mut` is always the mutable raw pointer type, since `mut` never starts an expression. `*T`, like `&T`, is a pointer type when `T` is a type and a dereference otherwise, decided when the operand is evaluated (section 5).
- [3.5.12] **Declarations.** A statement is a `decl_stmt` when it starts with `mut`, which never starts an expression (3.5.11); when it starts with an identifier and `:` not followed by `while`, `for`, or `loop`, which would make a label (9.11.6); or when the longest pattern that can be read from its start is followed by : or `:=`, a label’s : aside, as in .{ a, b }: Pair = e;. Otherwise it is read as an expression. After a `comptime`, the same makes it a `comptime_decl`. Each part of a `condition` is told apart the same way, so `if x` is a `bool` condition and `if x! := opt` a binding condition.
- [3.5.13] **Results.** `!` between two types is the result type, `T!E`, and binds looser than the prefix operators: `&T!E` is `(&T)!E`, and `?T!E` is `(?T)!E`. It does not chain, so `A!B!C` is an error; parenthesize. Neither `?` nor `!` follows a complete value, so `f()?` is an error that suggests `try f()`, and `f()!` one that suggests `catch` (9.10.1).
- [3.5.14] **Sets.** After an `is`, a `|` is always between two parts of the set, so a value that is computed with one is in parentheses, as in `u8 is (A | B)`. `is` binds looser than the prefix operators, so an optional pattern type is `?(u8 is 1..)`. A function or a closure may return one as it is, as in `fn f(): u8 is 1.. { … }`, but one that a function type returns, or that a closure's parameter has, is in parentheses, as in `fn(): (u8 is 1..)`. The lexer reads `..=` greedily, so a declaration has a space before its `=`: `n: u8 is 1.. = 5;`.

## 4. Packages, modules and names

[4.0.1] A package is a root file plus the directory of modules beside it, and it is the unit of compilation. Names are resolved lexically, with one namespace per scope and no overloading.

### 4.1 Packages, files and modules

- [4.1.1] **Packages.** A package is named after its root file: `game.hxl` is the root module of the package `game`. `hexc game.hxl`, or `hexc run` in the package’s directory or one below it, compiles and runs it.
- [4.1.2] **The module tree is the directory tree.** A file `name.hxl` is the module `name`, and its submodules are the files and directories in the directory `name/` beside it. In the package `game`, `game/physics.hxl` is the module `package::physics` and `game/physics/collide.hxl` is `package::physics::collide`.
- [4.1.3] A directory with no file of the same name beside it is a module with no items of its own, holding only its submodules.
- [4.1.4] Only the root file and what lies under its directory belong to the package; other files beside the root file do not. Files that do not end in `.hxl` are ignored. A module file or directory whose name is not an identifier, or is a keyword, is an error.
- [4.1.5] `mod name { items }` declares a module inline. An inline module has no files of its own, so a file module and an inline module of the same name in one module are a duplicate.
- [4.1.6] `use` and `mod` are module-level items only.
- [4.1.7] Module level holds items only. Data at module level is a `const` or a `static` (section 10.18), and a static is mutable only through a `Sync` type.
- [4.1.8] **Dependencies.** A package with dependencies has a manifest beside its root file, named after it: `game.toml` for `game.hxl`. It lists each dependency by the path of its root file, relative to the manifest: `dependencies = ["../math/math.hxl"]`. A package without a manifest depends only on `core`, which every package depends on. A dependency may also be the name of a library, as in `dependencies = ["std"]`, which stands for the path of that library’s root file in the folder of libraries that comes with the compiler. `base` and `std` are there. They are packages like any other, and nothing in the language or in `core` refers to either. `base` needs an allocator and no operating system, and holds the containers, shared ownership, and mathematics. `std` holds what needs an operating system, and names everything in `base` as its own, so that `use std::{List, String};` works. A manifest may also give the name of a linked library (10.22.13) on an operating system, as `link.vulkan = { windows = "vulkan-1" }` does; on any other, the library keeps the name it has in the source. What it says under `set` gives constants their values (14.1.11), and `target` and `cpu` say what the program is for (14.1.12).
- [4.1.9] Dependencies must not form a cycle, and a package that implements a trait it does not own for a type it does not own cannot be one (6.2.5). A program is a package and all its dependencies, and no two of its packages may have the same name.

### 4.2 Use and paths

- [4.2.1] `use a::b;`, `use a::b as c;` and groups `use a::{b, c as d};` bring names into scope. There are no glob imports. Every segment of a path but the last must name a module, so a variant or an associated item is reached through its type and is not imported.
- [4.2.2] A path starts with `package`, the root module of this package; with `super`, the parent module, where `super::super` is its parent; or with a name looked up like any other name (section 4.4), such as a dependency. Paths are the same in `use`, in expressions and in types: `package::physics::step`, `super::Vec2`, `math::sqrt`.
- [4.2.3] `package` and `super` only start a path. A `use` of either alone needs an `as`, since neither is a name to bind. `super` in the root module is an error.
- [4.2.4] A path into another package goes through its root module and sees the names that module makes visible, `pub use` re-exports included.

### 4.3 Visibility

| Written | Visible in |
| --- | --- |
| [4.3.1] (nothing) | the module that declares it and every module nested inside it |
| [4.3.2] `pub(super)` | the parent module and every module nested inside it |
| [4.3.3] `pub(package)` | the whole package |
| [4.3.4] `pub` | wherever its parent module is visible |

- [4.3.5] A path can be used only where every one of its segments is visible.
- [4.3.6] A file module has no declaration to carry a visibility; it is `pub(package)`.
- [4.3.7] A `use` binds its name with its own visibility, and must see what it names. So `pub use package::physics;` at the root lets other packages reach `game::physics` although the file module is `pub(package)`. A `use` naming the very item its module already binds under that name is not a second binding: it only widens that binding's visibility, never narrows it.
- [4.3.8] `pub(super)` in the root module is an error.
- [4.3.9] The fields of a struct or a raw union take the same visibilities, are private unless marked, and are independent of their type's visibility. The variants of a tagged union, payloads included, are visible wherever the union is, and must not be marked `pub`.
- [4.3.10] **Members.** A function or constant of an inherent impl takes the same visibilities and is private unless marked. The members of a trait, and of an impl of one, are visible wherever the trait is and must not be marked `pub`.
- [4.3.11] An item declared in a block is visible only there (4.4.4) and must not be marked `pub`.

### 4.4 Name resolution

- [4.4.1] **One namespace.** Types are values, so a type and a function must not share a name in one scope.
- [4.4.2] **Lookup order:** the scopes of the body from innermost outwards, then the item’s own parameters, then those of the impl or trait it is a member of, then the items of the blocks around the item from innermost outwards, then the module's items and imports, then the names of the package's dependencies, then the prelude. User names shadow prelude names. An item or import with the name of a dependency is an error.
- [4.4.3] **Multi-segment paths.** The first segment of a path such as `physics::step` is looked up like any name, unless it is `package` or `super` (section 4.2).
- [4.4.4] **Blocks.** Items declared in a block are visible throughout that block. A binding a statement declares is visible after the statement and may shadow an earlier binding. All the parameters of an item share one scope, whichever list they are in, and so do those of a closure, so a name must not be bound twice among them. A comptime parameter must be a plain name. Nested items cannot see the enclosing function's locals or parameters, or the enclosing `Self`; only closures capture.
- [4.4.5] **Patterns.** A single name in a pattern stands for what it names when that is known at compile time: a constant (9.12.19), a type, or a parameter (9.12.20). Otherwise it is a new binding, and so it is where a local of that name hides the other. `mut x` is always a new binding.
- [4.4.6] **`::` is for types and modules only:** `Color::red`, `Vec2::new`, `T::Output`, `package::math`. Fields and methods of values always use `.`.
- [4.4.7] **Qualified paths.** `(Type as Trait(args))::item` is a parenthesized cast followed by `::`. A cast's result is a value and can never come before `::`, so this shape always reads as a qualified path (section 6.1).
- [4.4.8] **Associated items.** A function in an `impl` is reached only as `T::f` or `x.f()`; one in a trait as `Trait::f` or through method lookup (section 9.8).
- [4.4.9] **Parameters in their own header.** A `<…>`, type, comptime, or origin parameter is in scope in the whole header of its item, before its declaration too, as `'o` is in `struct Ref(T: type('o), 'o)`. A runtime parameter is in scope in the types of the parameters after it, in the result type, in the `where` clause, and in every origin of the signature (10.8.2).
- [4.4.10] **Traits in scope.** A trait is in scope where a block around the code, its module, or the prelude binds it under any name, even a name that is shadowed there. The traits that bound a type parameter are in scope for values of that type.

### 4.5 The prelude

The prelude is every `pub` name bound at the root of `core` that is not a module (section 11.5). It contains:

- [4.5.1] the primitive types, `str`, `any`, `some`, and `simd`;
- [4.5.2] the types `Option`, `Result`, `Ordering`, `Global`, and `Chars`, the range types `Range`, `RangeInclusive`, `RangeFrom`, `RangeTo`, `RangeToInclusive`, and `RangeFull`, the iterator types `ArrayIter`, `SliceIter`, and `SliceIterMut`, and the adapter types `Mapped`, `Filtered`, `FilterMapped`, `Enumerated`, `Chained`, `Zipped`, `Taken`, `Skipped`, `TakenWhile`, and `SkippedWhile`;
- [4.5.3] the core traits `Int`, `Float`, `Lane`, `Allocator`, `Copy`, `Clone`, `Drop`, `Bits`, `Send`, `Sync`, `Reflect`, `Sized`, `Default`, `Eq`, `Ord`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, `Shr`, `Index`, `IndexMut`, `Deref`, `DerefMut`, `Call`, `CallMut`, `CallOnce`, `Iterator`, `Collect`, `Hash`, `Hasher`, `Debug`, `Format`, and `Write`;
- [4.5.4] the formatting types `FormatSpec`, `Align`, `FormatKind`, `Formatter`, and `WriteError`, and the functions `write` (section 11.3), `discard` (10.5.1), and `err` (9.6.4);
- [4.5.5] the reflection types `TypeInfo`, `Primitive`, `StructInfo`, `StructKind`, `UnionInfo`, `UnionKind`, `TypeArg`, `Field`, `ArrayInfo`, `RefInfo`, `FnInfo`, `ConstraintInfo`, `TraitInfo`, `Decl`, `DeclKind`, `FnDecl`, `Param`, `Layout`, `LayoutError`, `AllocError`, `TypeId`, `Attrs`, and `Attr`, and the trait `Attribute` (section 7.8);
- [4.5.6] the functions of section 7.7 that are called without an `@`. The others there are reached only as `@name(…)`;
- [4.5.7] the types `Tokens`, `Text`, `Source`, `Item`, and `Name`, and the macros `fmt`, `panic`, `assert`, `assert_eq`, `derive`, and what `derive` is given: `copy`, `default`, `clone`, `eq`, `ord`, `hash`, and `debug` (section 7.10).

### 4.6 Attributes

[4.6.1] Attributes are a closed set of instructions to the compiler. `#[a, b(x)]` before an item applies to that item. `#![a, b(x)]` at the start of a file applies to the module the file is, and at the start of an inline module’s body to that module; module attributes come before every item and doc comment there, and appear nowhere else. Which attributes an item or a module accepts is checked after parsing. One that makes a promise the compiler cannot check is written inside `unsafe(…)`, and only it is.

| Attribute | Applies to | Meaning |
| --- | --- | --- |
| [4.6.4] `#[intrinsic(name)]` | `fn`, `struct` in `core` | The compiler supplies the operation or type named `name`. |
| [4.6.5] `#[builtin]` | `fn` in `core` | The function is called as `@name(…)`, and its name is bound nowhere (7.7.1). |
| [4.6.6] `#[special(name)]` | builtin `fn` in `core` | The checker types the call itself (section 7.7). |
| [4.6.13] `#[global_allocator]` | `static` | `Global` takes its memory from the static, whose type implements `Allocator` and `Sync` (10.20.4). It is one of the program’s hooks (14.5.1). |
| [4.6.14] `#[repr(C)]`, `#[repr(align(N))]` | `struct`, all-`void` `union` (5.3.2) | `C` gives the type C’s layout, its fields in declaration order, so it is FFI-safe when its fields are (10.22.2). Without it, a struct’s fields may be reordered (5.3.7). `align(N)`, with `N` a compile-time power of two no smaller than the type’s natural alignment, raises the alignment to `N` and rounds the size up to a multiple of it. It combines with `C`, as `#[repr(C, align(64))]`, and `N` may name the type’s parameters. |
| [4.6.15] `#[thread_local]` | `static` | Each thread has its own instance, reached only through NAME.with (10.24.7). |
| [4.6.16] `#[trap_handler]` | `fn(info: &TrapInfo): never` | The function runs when the program traps (14.6.1). It is one of the program’s hooks (14.5.1). |
| [4.6.27] `#[unsafe(start)]` | `fn(stack: *usize, main: F): never` | The program begins with the function, which is given `main` (14.5.3). It is one of the program’s hooks (14.5.1). |
| [4.6.18] `#[inline(always)]`, `#[inline(never)]` | `fn` | Every direct call of the function is inlined whatever its size, or none is. A cycle of always-inlined calls is an error. |
| [4.6.19] `#[cold]` | `fn` | The function is rarely called: paths to its calls are laid out as unlikely, and it is not inlined. |
| [4.6.28] `#[at_caller]` | `fn` | A trap in the function’s own body is reported where the function is called (4.6.29). |
| [4.6.20] `#[unsafe(link_section("name"))]` | `fn`, `static` | Places the item in that object-file section, as vector tables and boot code need. The author promises that the item is what the section must hold. |
| [4.6.21] `#[unsafe(export_name("name"))]` | `fn`, `static` | Gives the item that linker symbol. Two items with one symbol are an error. The author promises that whatever else uses the symbol, in any library, expects this item. |
| [4.6.30] `#[config]` | `const` | A build may give the constant another value (14.1.9). |
| [4.6.22] `#[target_feature(f, …)]` | `fn` | The function is for processors with those features (14.1.7). |
| [4.6.23] `#[naked]` | `fn` | The function is only its assembly, with no frame set up or torn down by the compiler (14.8.8). |
| [4.6.25] `#[must_use]` | struct, union | An expression statement or a deferred statement that throws away a value of the type causes a warning. `_ := e;` says that it is meant. `Result` has it. |
| [4.6.26] `#[link("name")]` | `extern "C"` block | The library supplies the items of the block (10.22.13). |

[4.6.7] `#[intrinsic]`, `#[builtin]` and `#[special]` are allowed only in `core`. User attributes are written `[[…]]` (4.6.8).

[4.6.29] **Traps of the caller.** `#[at_caller]` is for a function that traps when its caller has made a mistake, as `List::insert` does for an index past the end:

- Every trap in its body counts, a check of the language as well as `@panic`. What it calls reports its own, unless that is marked too: then the place is that of the first caller that is not marked.
- It is no part of the function’s type, and it belongs to one body. An impl’s method has it only when it is written there, whatever the trait has.
- A call through a function type, a parameter that is callable, or an `any(…)` does not say what it calls, and a drop is no call that is written. So a trap is then reported where it is, as it is in a closure inside the function.
- It is an error on a function without a body, and on one that is called from outside of Hexlang: an `extern` function, one with an `export_name`, a start function, and a trap handler.

[4.6.8] **User attributes.** `[[e1, e2, …]]` before an item, a field, a union variant, or a parameter of a declared function attaches attributes to it. Several groups may come before one target; their attributes are taken in source order. An item may carry both `#[…]` and `[[…]]`. The parser reads `[[` and `]]` as two brackets each, and only in these positions. They are user attributes only when what they annotate follows them, so the parameter [[a, b]]: T is an array pattern.

[4.6.9] Each `ei` is a compile-time expression whose type implements `core::Attribute(T)`, where `T` is the type of what it is attached to: the field’s, the parameter’s, or the variant’s payload’s, and `void` for an item. `T` takes part in inferring `ei`, so in `[[Min { value: 1.0 }]]` on an `f32` field the `1.0` is an `f32`, and an attribute that does not fit is an error where it is written. One that fits anything is declared as `impl<T> Attribute(T) for Rename {}`. The value is static data, so its type is `Sync`, which `Attribute` requires (10.18.8), and has no `Drop` impl and no `UnsafeCell` in it.

[4.6.10] The compiler gives user attributes no meaning; only reflection reads them (7.8.16). The same attribute type may appear more than once on one target.

[4.6.11] Only what is declared by name carries attributes. Anonymous types, closures’ parameters, impls, `use` items, and `extern` blocks carry none; the items in an impl or an `extern` block do.

[4.6.12] An attribute on a struct or union, or on one of its fields or variants, may depend on that type’s parameters, and is then computed for each instance, when a description of that instance lists it. An attribute anywhere else must not depend on a parameter. Every attribute that depends on none is computed once, whether or not anything reads it, so a mistake in one is always an error.

## 5. Types

[5.0.1] A type is a compile-time value of type `type`, written with the ordinary expression grammar and evaluated during checking. Types do not exist at run time, except through reflection (section 7.8).

### 5.1 Primitive types

| Type | Values | Size |
| --- | --- | --- |
| [5.1.1] `bool` | `true`, `false` | 1 byte |
| [5.1.2] `char` | a Unicode scalar value | 4 bytes |
| [5.1.3] `i8 i16 i32 i64` | two's-complement integers | 1, 2, 4, 8 bytes |
| [5.1.4] `u8 u16 u32 u64` | unsigned integers | 1, 2, 4, 8 bytes |
| [5.1.5] `f32 f64` | IEEE 754 floats | 4, 8 bytes |
| [5.1.6] `void` | the one value `{}` | 0 bytes |
| [5.1.7] `never` | no values; the type of expressions that do not finish | 0 bytes |
| [5.1.8] `str` | UTF-8 text; unsized, used as `&str` | — |
| [5.1.10] `isize usize` | pointer-sized integers (section 14.2) | the target’s pointer size |

[5.1.9] `usize` is the type of every length, capacity, index, and size in the language, in `core`, and in `base`.

[5.1.11] **Integers of any width.** `iN` and `uN`, for every `N` from 1 to 64, are integer types with the range of `N` bits: `u3` holds 0 to 7, and `i1` holds -1 and 0. `i8` to `i64` and `u8` to `u64` are the ones whose width is a whole number of bytes. A value of an `N`-bit type occupies the smallest of 1, 2, 4, or 8 bytes that holds `N` bits, aligned to its size, and the bits beyond `N` are always zero for an unsigned type and copies of the sign bit for a signed one. Such a type is therefore `Bits` (10.17.9) only when `N` is 8, 16, 32, or 64. Arithmetic is checked, wraps, and saturates at `N` bits (section 13.2), literals must fit `N` bits, and `as` converts to and from every other integer type as 9.5 says. Inside a packed struct (section 5.8) such a field occupies exactly `N` bits.

### 5.2 Compound types

| Type | Meaning |
| --- | --- |
| [5.2.1] `&T`, `&mut T` | A reference: the address of a `T`, with an origin naming what it borrows; `&'o T` and `&mut 'o T` write the origin (section 10.8). |
| [5.2.2] `?T` | An optional, `Option(T)`: a `T` or nothing (section 5.7). |
| [5.2.8] `T!E` | A result, `Result(T, E)`: a `T`, or an error `E` (section 5.7). |
| [5.2.3] `[T; N]` | A fixed array of `N` values; `N` is a compile-time integer. |
| [5.2.4] `[T]` | An unsized slice; it exists only behind `&`, `&mut`, or a raw pointer. |
| [5.2.5] `struct { a: A, b: B }` | An anonymous struct with named fields. |
| [5.2.6] `struct { A, B }` | A tuple: an anonymous struct with positional fields `.0`, `.1`. |
| [5.2.7] `union { a: A, b }` | An anonymous union; a field without a type is `void`. |
| [5.2.9] `fn(A, B): R` | A pointer to a function, or to a closure with no captures; `: R` omitted means `void`. |
| [5.2.10] `any`, `any(T1, …)` | An unsized value of unknown type, used behind references (section 8). |
| [5.2.11] `*T`, `*mut T` | A raw pointer, `*T` or `*mut T`, never null; `?*T` may be. Dereferencing one requires `unsafe` (section 10.21). |
| [5.2.17] `*own T` | An owning pointer to a `T` in a heap block of its own; dropping it drops the value and frees the block (10.20.7). |
| [5.2.12] `type`, `type(T1, …)` | The types of types: `type` holds every type, and `type(T1, …)` the types that implement every listed trait. A value of either is a type. |

[5.2.13] Unsized types (`str`, `[T]`, `any`, and foreign types (10.22.9)) are never held by value, only behind references, raw pointers, and, except for foreign types, `*own`.

- [5.2.14] A type **holds** an unsized type by value when it is one, or when one is a field, an element or the value of an optional inside it, at any depth: `[str; 2]`, `?any`, a struct with a field of type `str`, and `List(str)`, whose parameter asks for a size (5.2.16). What a reference points at may be unsized itself, as in `&str`, but its parts are held by value all the same, so `&[str]` holds `str`.
- [5.2.15] A parameter, a return type, a field, a local, an element type and the type given to `sizeof`, `alignof` or `layout` must not hold an unsized type. Each is an error where it is written, or, for a local whose type is inferred, as `x := *s;` gives, where it is bound.
- [5.2.16] **`Sized`.** A type parameter may stand for an unsized type, as `T` does in `impl<T: type(Eq)> Eq for &T` for `&str`. Every other type has the marker trait `Sized`, and no impl gives it. A type parameter has it where its declaration holds a value of it: in a parameter, the result, a field, or a bound, as `A` and `B` in `F: type(fn(A): B)`. What implements a trait has it when a method without a default body holds a value of `Self`, as `Clone` does, and each of the trait’s associated types when such a method holds a value of that, as `next` does of `Self::Item`. Anything else that needs the size asks for it: `struct Vec(T: type(Sized)) { ptr: *T, len: usize }` holds only a pointer. What a function computes from a parameter has a size where the function says so, as `fn Pair(T: type(Sized)): type(Sized)` does, and a declaration or a body that holds a value of a `Pair(T)` needs it to. So a generic body is checked once, and a type without a size is an error where it is given, as in `Vec(str)`.

### 5.3 Named types

- [5.3.1] `struct Name(params) where preds { fields }` and `union Name(params) where preds { fields }` declare nominal types. Each parameter is `name: type`, such as `T: type` or `N: usize`, and the type is applied to arguments in parentheses: `Grid(f32, 8, 8)`.
- [5.3.2] **Tags.** `union(B) Name { … }` stores its tag as a `B`, which must be an integer type and is `u32` when left out. A `void` variant of a named tagged union may be given its tag’s value: `union(u8) Color { red = 1, green, blue }`. A variant without `= value` is one more than the previous variant, starting at 0. Each value, given or counted on, must be a value of `B`: `union(u8) E { a = 255, b }` is an error at `b`. An anonymous union gives no values. A union whose variants are all `void`, named or anonymous, is an **all-void union**: it is its tag and nothing else. A named one implements only the traits written for it (6.5.8).
- [5.3.3] Named types are nominal: two declarations with the same fields are different types. Anonymous types are structural: two anonymous types with the same fields in the same order are the same type.
- [5.3.4] `Self` inside a trait or impl is the implementing type. Inside the declaration of a struct or union it is that type, applied to its own parameters, as in `next: ?*own Self`.
- [5.3.5] **Finite size.** A type must not hold itself by value, directly or through other types. The error names the types on the way round. What a reference, a raw pointer, or a `*own` points at is not held by value, so `next: ?*own Self` is fine.
- [5.3.6] **Distinct names.** No two fields of a struct and no two variants of a union may have one name, and no two variants of a union one tag value. This holds for anonymous types too.
- [5.3.7] **Layout.** The compiler orders the fields of a struct, a tuple, an anonymous struct, and the captures of a closure so that there is no padding between them, only after the last. So the size is the sum of the fields’ sizes, rounded up to the largest alignment among them: `struct A { a: u8, b: u32, c: u8 }` is 8 bytes. The order is not specified: every use of a type sees the same one, `@offsetof` reports it, and code that depends on it declares the struct `#[repr(C)]` (4.6.14), which keeps declaration order and pads as C does. `#[repr(align(N))]` alone still leaves the order to the compiler. Everything else that goes by the order of fields uses declaration order: drops (10.4.9), the evaluation of a literal, and reflection (section 7.8).
- [5.3.8] **Open unions.** A named all-void union whose last entry is `_`, as `union(i32) VkResult { success = 0, not_ready = 1, _ }`, may hold any value of its tag type, listed or not. It is for values that come from outside the program, as C enums and file formats have. The `_` is not a variant: it has no name and no value. A `match` on an open union needs an arm for the values not listed (9.11.2), any integer converts to it with `as` (9.5.14), and it may implement `Bits` when its tag type is `Bits` (10.17.9). A value not listed is shown as its number, as `VkResult(-13)`.

### 5.4 Type arguments

A type's arguments are part of its identity, so each must have one canonical form:

- [5.4.1] **Allowed kinds:** types, integers, `bool`, `char`, and values of all-void unions. Floats, strings, references and structs cannot be type arguments.
- [5.4.2] **Integer arithmetic is normalized** as polynomials: `Grid(T, N + M)` and `Grid(T, M + N)` are one type, and `[T; N + M]` equals `[T; M + N]`.
- [5.4.3] **Other integer operations** (`/`, `%`, `<<`, `>>`, `&`, `|` and `^`) on parameters stay as opaque terms, equal only when written the same way. Each is computed once its parameters are known. A term that cannot be computed then, such as `N / D` with `D = 0`, is an error where it is written, naming the values.
- [5.4.4] **Constants** used in a type, as in `[u8; SIZE]`, are computed at compile time.
- [5.4.5] **Values in types** are computed exactly, and the result must be a value of the type where it is used: an array length a `usize`, an argument a value of its parameter's type, which `300` is not for `struct S(N: u8)`. Otherwise it is an error where it is written, naming the values; when they come from generic parameters, a note points at the use that gives them.

### 5.5 Type functions

[5.5.1] A function that returns `type` is a type function: `fn Pair(T: type(Sized)): type(Sized) { struct { a: T, b: T } }`. It runs only at compile time (5.6.5). A parameter that it uses inside a type is `comptime`, as anywhere else: `fn Block(T: type(Sized), comptime N: usize): type(Sized) { struct { items: [T; N] } }`. What it returns is a **computed type**, and a call of it may be written wherever a type is.

- [5.5.2] With concrete arguments, `Pair(i32)` is evaluated at compile time and is an ordinary type with all its fields.
- [5.5.3] Applied to a generic body's own parameters, `Pair(T)` is kept as written and computed per instantiation. Inside that body its result is opaque except for its declared bound: it is not `Copy`, and has no known size, unless the bound says so. It does not take part in inference, so a generic call through it names its arguments, as in `same<i32>(p)`.
- [5.5.4] When generic code needs the fields, declare a named type constructor instead: `struct Pair(T: type) { a: T, b: T }`.
- [5.5.5] An alias is transparent instead: with `const Pair(T: type): type = struct { a: T, b: T };`, generic code sees the fields (7.6.7). So `const` always gives an alias, `fn` always a computed type, and the declaration shows which one generic code meets.

### 5.6 Type values

- [5.6.1] A value of type `type` exists only at compile time. Such values may appear only in comptime positions: the bodies of functions that return `type`, the values of constants (which are computed at compile time, section 7.6, so a constant written without a type may be a type or a constraint), comptime arguments and other compile-time code (section 7). Anywhere else a type value is an error.
- [5.6.2] `type(Trait, …)` is itself a type: the type of the types that implement every listed trait. A parameter, constant or function result of that type holds such a type, and a constant whose value is one is a trait alias: `const Num = type(Add, Sub, Mul);`, used as `T: Num`.
- [5.6.3] **Comptime-only types.** A type is comptime-only when it is `type`, a constraint `type(…)` or `module`, or a struct, union, tuple, array, slice, optional, reference, or pointer type with a comptime-only part, or a function type with a comptime-only parameter or result; a named type counts by its fields. `TypeInfo` and every reflection struct that holds a type are comptime-only.
- [5.6.4] A value of a comptime-only type exists only at compile time, as 5.6.1 says of type values. Run-time code may read a part of a compile-time value whose type is not comptime-only, such as `f.name` of a `comptime for` item `f`; the part is then read as a constant. No static, and no local, parameter, result, field, or temporary of run-time code, has a comptime-only type.
- [5.6.5] A call of a function with a parameter not marked `comptime`, or a result, of comptime-only type is evaluated at compile time wherever it is written, and in run-time code every argument must be a compile-time value. Such a function runs only at compile time: its body may hold type values, and it is never exported or compiled for run time. A `comptime` parameter or a type parameter does not make a function one of these, whichever list it is in, since what is given for it is known before the function runs (7.1.2, 7.6.5). So `fn count(T: type): usize` is a function of the program: its body holds no types while it runs, and goes through the fields of `T` with a `comptime for` (7.5.13).
- [5.6.6] **Module values.** A path that names a module, such as `game::systems`, `package` or `super`, is a value of type `module`, which exists only at compile time (5.6.3). Two module values are equal when they name the same module.
- [5.6.7] **Constraint types are sets.** A constraint type `type(K…)` is the set of its traits, with every supertrait they require added (6.1.4). Order, repetition, and supertraits written out make no difference, so `type(Add, Eq) == type(Eq, Add)` and `type(Ord) == type(Ord, Eq)`, and `type()` is `type`. A constraint constant listed inside `type(…)` contributes its traits (7.6.8).
- [5.6.8] **Using one constraint type as another.** A value of `type(K1)` may be used where `type(K2)` is expected when every trait of `K2` is among those of `K1`, and a value of any constraint type may be used where `type` is expected. A value of `type`, or of a constraint that promises less, may be used where `type(K)` is expected, and must then satisfy `K`, checked as 7.6.10 says. These are the only conversions between types of types; section 10.10 covers run-time types.
- [5.6.9] **What `type(…)` holds.** Traits, constraint constants, and origin bounds such as `'static` (10.9.4), wherever it is written, so `const Component: type = type(Send, Sync, 'static);` may bound a parameter, and a trait may require `'static` as it requires a supertrait. The type checker checks the traits, and the borrow checker the origins. Compile-time code sees no origin (10.15.1), so `==`, `is`, and reflection see the traits alone, and `T is Component` causes a warning that it does not test the `'static`. A list built by running code would lose an origin bound, so writing one there is an error: a constant that holds one is transparent (7.6.8).
- [5.6.10] **Bounds are promises.** `P: X` always says that `P` is a value of type `X`. So `T: type(K1, K2)` is a type that keeps every promise in the list: a caller must meet each one, and the body may rely on it. `T` alone, or `T: type`, promises nothing, and any type may be given for it. A body may move, drop, store, and borrow a value of any type, whatever its bounds. Traits, constraint constants, and origin bounds are the only promises. Naming any other type in the list, as in `type(File)`, is an error.

### 5.7 Optionals and results

```
pub union(u8) Option(T: type) { none, some: T }

#[must_use]
pub union(u8) Result(T: type, E: type) { ok: T, err: E }
```

- [5.7.1] **Two unions.** `Option` and `Result` are declared in `core` and are ordinary unions: they are built, matched, moved, and borrowed as any other. `?T` is another way to write `Option(T)`, and `T!E` another way to write `Result(T, E)`. The compiler knows three more things about them: which variant holds the **success value**, `some` and `ok`; that a value becomes one by coercion (9.6.4); and the layout of an `Option` (5.7.3).
- [5.7.2] `??T` is a type of its own, with two layers.
- [5.7.3] **Layout of an optional.** `?&T`, `?&[T]`, `?&str`, and `?&any(…)`, and their `&mut` forms, are the size of the reference, because a reference is never 0, and `.none` is stored as 0. The same holds for `?*T`, `?*mut T`, `?*own T`, and `?` of any function type, since nothing is at address 0. More generally, when `T` has a value it never uses, `?T` has the size and alignment of `T` and stores `.none` as one of those: `?bool` is 1 byte, `?char` is 4, and `?List(T)` is the size of a `List(T)`. Besides references, pointers, and function types, the types with unused values are `bool`, `char`, integers whose width is not a whole number of bytes, pattern types (5.10.5), unions with unused tag values, which an open union has only when its tag type does (5.3.8), optionals with values left over, and any struct, tuple, or closure that holds one of these. `Uninit(T)`, `UnsafeCell(T)`, raw unions, packed structs, arrays, and vectors have none. Which value stands for `.none` is not specified, except for references, pointers, and function types, where it is 0. Every other `?T` stores its `u8` tag, so `?u8` is 2 bytes.
- [5.7.4] **What works on both.** `x catch other` is the success value or another (9.13.3), `try x` is the success value or returns the failure (9.13.2), and the pattern `p!` matches the success value (9.12.9). Nothing else is special about them, and no other type has these forms.

### 5.8 Packed structs

```
struct(u32) Control {
    enable: bool,
    mode: u3,
    reserved0: u4,
    prescaler: u12,
    reserved1: u12,
}
```

- [5.8.1] **Declaration.** `struct(B) Name { fields }`, where `B` is an unsigned integer type, declares a packed struct. Its fields are bit fields laid out from the least significant bit of a `B` in declaration order, and it has the size, alignment, and ABI of `B`. That is its whole layout, so it takes no `#[repr(…)]`.
- [5.8.2] **Fields.** A field may be an integer of any width (5.1.11), `bool` as one bit, a named all-void union, which takes its tag type’s width, or another packed struct, which takes its backing type’s width. Its type has no `Drop` impl, since a `drop` borrows its value and a field cannot be borrowed (5.8.3). The widths must add up to exactly the width of `B`. A field named `_` is an error: bits a program does not use are named fields like any other, such as reserved0 above, and a literal gives them a value (9.9.1).
- [5.8.3] **Access.** Reading a field extracts its bits; writing one changes only its bits, by reading and writing the whole value. A field is not a place of its own: `&r.mode`, `&mut r.mode`, and `@raw(r.mode)` are errors, and so is a pattern that would bind one by reference. Where the compiler borrows it, as for `r.mode == .fast`, a `&Self` call, or the guard of a `match`, it borrows a copy. The struct as a whole is an ordinary value that can be borrowed, compared when it implements `Eq`, and passed anywhere.
- [5.8.4] **Kind.** A packed struct may implement `Copy` (6.3.2). It cannot implement `Drop`.
- [5.8.5] **`Bits`.** A packed struct may implement `Bits` (10.17.9) when every pattern of each field’s bits is a valid value of the field: an integer, a `bool`, which is one bit here, an open union (5.3.8), an all-void union with a variant for every value of its tag, or a packed struct that is `Bits`. `bitcast` between it and `B` is then safe (10.17.15); otherwise it requires `unsafe`, as for any type that is not `Bits`.
- [5.8.6] **Device registers.** `read_volatile` and `write_volatile` (10.21.6) on a packed struct read or write the whole backing integer once, so a register’s fields are updated by reading the value, changing fields, and writing it back.
- [5.8.7] **Reflection.** `@typeinfo` describes a packed struct as a `struct_type` that records the backing type and each field’s bit offset and width.

### 5.9 Vector types

```
fn dot(mut a: &[f32], mut b: &[f32]): f32 {
    mut sum: simd(f32, 8) = splat(0.0);
    while a.len() >= 8 {
        sum += simd(f32, 8)::load(a) * simd(f32, 8)::load(b);
        a = &a[8..];
        b = &b[8..];
    }
    rest := simd(f32, 8)::load_partial(a) * simd(f32, 8)::load_partial(b);
    (sum + rest).reduce(.add)
}
```

- [5.9.1] **`simd(T, N)`** is a built-in type constructor, the type of a vector of `N` lanes of `T`. `T` must implement the sealed core trait `Lane`, which exactly the integer types of 8, 16, 32, and 64 bits, `isize`, `usize`, `f32`, and `f64` implement; `N` is a compile-time power of two from 1 to 64. Generic code takes the two as parameters, as `T: type(Lane), N: usize`. A vector may be larger than the registers of the processor, and is split then (11.9.5).
- [5.9.2] **Layout.** A vector’s size is `N * size(T)` bytes, and its alignment is its size up to at most 64. The lanes are stored in order, lane 0 at the lowest address. The layout is the same on every target.
- [5.9.3] **Kind.** A vector of numbers is `Copy` and `Bits`, so `bitcast` converts between it and any `Bits` type of the same size (10.17.15), another vector included.
- [5.9.4] **Masks.** `core::vector::Mask(T, N)` is what comparing two `simd(T, N)` gives: whether it holds for each lane. It is an ordinary struct of `core`, `Copy` but not `Bits`, and only its methods look inside (11.9.8). It is for lanes of `T`, since that is how processors keep one; `m.cast<U>()` makes it one for lanes of `U`. Masks support `&`, `|`, `^`, and `~` lane by lane.
- [5.9.5] **Literals.** A struct literal of `N` elements, `.{ 1.0, 2.0, 3.0, 4.0 }`, builds a vector when a vector type is expected; it must have exactly `N` elements. `splat(x)` gives every lane the value `x` (7.7.36). A scalar is never converted to a vector implicitly: `v * 2.0` is an error, and `v * splat(2.0)` is written.
- [5.9.6] **Arithmetic** applies the scalar operator to each pair of lanes, with the scalar’s rules. Integer `+`, `-`, `*`, `/`, `%`, and shifts are checked, trapping when any lane would (section 13.2); the wrapping and saturating forms `+% -% *%` and `+| -| *| <<|` exist as for scalars; bitwise operators and unary `-` apply per lane. Float lanes follow IEEE 754, and no operation is fused unless `mul_add` is called. Both operands have the same type, except that a shift amount may be a vector of an unsigned type with the same `N`. These operators are implemented in `core` through the traits of section 6.4.
- [5.9.7] **Comparisons.** `==`, `!=`, `<`, `<=`, `>`, and `>=` on two vectors of one type give the `Mask` of the lanes where the comparison holds. They are compiler operations, not calls of `Eq` or `Ord`, and vectors implement neither trait. Whole vectors are compared with `(a == b).all()`.
- [5.9.8] **Lanes.** `v[i]` reads lane `i`, and `v[i] = x` on a `mut` place writes it. A lane is not a place of its own: `&v[i]`, `&mut v[i]`, and `@raw(v[i])` are errors. A format string borrows what it shows, so a lane is read first, as in `x := v[i];`. A constant index is checked at compile time; an index computed at run time traps when it is not below `N`.
- [5.9.9] **Conversions.** `as` converts between vectors with the same `N`, converting each lane as 9.5 says for scalars. A vector and `[T; N]` convert with `from_array` and `to_array` (11.9.12).
- [5.9.10] **FFI.** A vector passed by value in a foreign signature is an error, because C ABIs pass vectors differently; a vector may cross behind a pointer, where its layout is 5.9.2’s.
- [5.9.11] **Reflection.** `@typeinfo` describes a vector as a `simd_type` that records the lane type and `N`.

### 5.10 Pattern types

- [5.10.1] **`T is S`** is the type whose values are the values of `T` that are in the set `S`. `T` is an integer type or `char`, and not a pattern type itself. A constant gives one a name, as it does any type:

```
const Percent: type = u8 is 0..=100;
const NonZero: type = u32 is 1..;
const Letter: type = char is 'a'..='z' | 'A'..='Z';
const Index(N: usize): type = usize is 0..N;
```

- [5.10.2] **The set** is one or more parts with `|` between them. A part is one value, or a range: `a..b`, which leaves out `b`, `a..=b`, which has it, or `a..`, `..b`, or `..=b`, which go to the last value of `T` or start at its first. The order of the parts does not matter, and two of them may have values in common. Each value that is written must be one of `T`, and is known at compile time as any value in a type is, so it may name a parameter (7.6.11).
- [5.10.3] **No values.** A range with no value in it, such as `5..5`, is an error where its ends are known. One that has none only for some arguments is no error, and `Index(0)` is a type without values.
- [5.10.4] **One type.** Two pattern types are the same type when they are on the same `T` and have the same values, as `u8 is 0..10`, `u8 is 0..=9`, and `u8 is 5..10 | 0..5` do. In generic code, two ranges are the same when their first values and the values just past their last are the same by 5.4.2 and 7.6.11. So a `usize is 0..8` given for an `Index(N)` tells that `N` is 8.
- [5.10.5] **Layout.** A pattern type has the size and the alignment of `T`, and is passed as `T` is. The values that are not in the set are unused, so `?NonZero` is 4 bytes (5.7.3), and `.none` is stored as 0 where 0 is one of them.
- [5.10.6] **What the compiler relies on.** A value outside the set is not valid (10.21.10), and only `unsafe` code can make one, so no pattern type is `Bits`. The program is compiled with that known: `a[i]` with an `i: Index(N)` on a `[T; N]` needs no check, nor does a division by a `NonZero`.
- [5.10.7] **Becoming a `T`.** A value of a pattern type is a `T` wherever one is expected, by a coercion (9.6.12), and `as` converts it as it converts a `T`. Only one coercion applies at a place, so a `p: Percent` is `p as u8` where a `?u8` is expected. A parameter `P: type(Pattern)` stands for a type whose `T` is not known, so a value of it stays a `P`.
- [5.10.8] **What holds one** does not convert: a `List(Percent)`, a `?Percent`, or a `&[Percent]` is not one of `u8`.
- [5.10.9] **Operators** take an operand of a pattern type as a `T`, and give what they give for a `T`: with a `p: Percent`, `p + 1` is a `u8`, and `p == 200` is `false`. The bounds of a range and an index are taken as a `T` too. `p += 1` is an error, since the sum is a `u8`.
- [5.10.10] **Methods.** A method call looks at the pattern type first, and then at `T`. A method of `T` that takes a `&mut` is an error, since it could leave another value there.
- [5.10.11] **Literals.** A number or `char` literal has the pattern type that is expected of it, and must be in the set: `p: Percent = 101;` is an error. When the set names a parameter, the literal must be in it for every argument. Nothing else of the type `T` becomes a value of a pattern type by itself, and inference never chooses one for it.
- [5.10.12] **Checking a value.** `core::num::narrow<P>(x)` gives a `?P`: `x`, or `.none` when it is not in the set (11.8.19). `as` does not check, so `x as Percent` is an error.
- [5.10.13] **Traits.** A pattern type implements `Copy`, `Clone`, `Eq`, `Ord`, `Hash`, `Debug`, `Format`, `Send`, and `Sync` as `T` does, and like every type `Sized` and `Reflect`. It also implements `core::num::Pattern`, which no other type does, and whose constant `Base` is `T`. It implements nothing else, so it has no `Default` and is no `Int`, and no impl is written for one (6.2.2). A struct with a field of a pattern type may have any impl.
- [5.10.14] **`match`** on a pattern type takes the patterns of a `T`, and covers every case when it covers the set. One whose set names a parameter must cover all of `T`. An arm for values that are not in the set never runs, which causes the warning of 9.11.13.
- [5.10.15] **Where none may be.** A pattern type is not the tag type of a union, the type before the name of a packed struct, the type of a packed struct's field, or the lane of a vector.
- [5.10.16] **As a value.** In code that runs at compile time, `T is S` is a type when a value or a range comes after the `is`, and asks whether `T` meets a constraint when a type does (7.3.1). The set names no local of that code, whose value is known only when it runs; a constant with a parameter takes it, as in `Index(n)`.

## 6. Traits and implementations

[6.0.1] A trait names a set of functions and associated constants that a type provides. Traits give static dispatch through generic bounds (section 7) and dynamic dispatch through trait objects (section 8).

### 6.1 Traits

```
trait Ord is type(Eq) {
    fn cmp(a: &Self, b: &Self): Ordering;
}
trait Add(Rhs: type) { const Output: type; fn add(a: Self, b: Rhs): Self::Output; }
```

- [6.1.1] **Methods** are the trait's functions, with or without default bodies. There is no `self` keyword: a receiver is an ordinary first parameter, usually typed `Self`, `&Self` or `&mut Self`, and method syntax works through uniform calls (section 9.8).
- [6.1.2] **Associated constants** are `const NAME: T;`, optionally with a default value. An associated type is an associated constant of type `type` or `type(…)`, as in `const Output: type(Copy) = i32;`, and is named `Self::Output` or `T::Output`. An associated constant is read through a type, as `T::N`, `S::N` or `Self::N`, and is looked for as an associated function is: in the type's inherent impls first, then in the traits in scope that the type implements. One name found in two of those traits is an error. A trait's constant comes from the impl chosen for the type, or from the trait's default when the impl leaves it out, and is chosen for each instance of generic code. An associated type read this way is a type, so it is a value only in code that runs at compile time, as in `comptime if T::Output == T`. In a type, `T::Output` on a generic parameter reads the item from the first of its bounds, or the traits they require, that declares it, and `S::Output` on any other type reads it from the type's inherent impls first, as an expression does, and otherwise from the one impl for `S` whose trait declares it; two such impls, as `Mul(i32)` and `Mul(S)` give, are an error. A **qualified path**, `(S as Trait(args))::item`, names the trait and its arguments, and reads `item` from that trait alone: a function, a constant or an associated type, in types and in expressions alike. `S` must implement the trait. It picks between two traits that declare one name and between impls of one trait with different arguments, as in `(V as Mul(i32))::Output`, `(S as K)::N` and `(S as K)::zero()`.
- [6.1.3] **Parameters.** `trait Name(P: type, …)` takes parameters like a type constructor. A trait applied to arguments, such as `Add(f32)`, is a trait reference.
- [6.1.4] **Supertraits.** `trait Ord is type(Eq)` requires every implementor of `Ord` to implement `Eq`. A bound on `Ord` also gives `Eq` (bounds are *elaborated* through supertraits). Supertraits may require each other.
- [6.1.5] **`where`** on a trait states facts about `Self` and its parameters, which hold for each impl (section 7.4).
- [6.1.6] **Fixing associated constants.** After its arguments, a trait reference may fix associated constants by name: `Iterator(Item = i32)`, `Add(f32, Output = f32)`. In a bound, `T: type(Iterator(Item = i32))` is also the fact `T::Item == i32` (7.4.3). In `any(…)` and `some(…)` it fixes what the trait object or opaque type exposes (8.3.3, 8.7.1). What is fixed must meet the bound the trait declares for it, and the traits listed together, with those they require, must not fix one constant in two ways. Otherwise the type is an error where it is written: with `const Item: type(Copy)` in `Source`, generic code would copy the items of an `any(Source(Item = String))`.

### 6.2 Implementations

- [6.2.1] `impl<params> Trait for Type where preds { items }` implements a trait. `impl<params> Type { items }` adds inherent functions.
- [6.2.2] **Impl heads:** the implementing type must be a type constructor applied to distinct parameters of the impl, or a type with no parts, so finding an impl is a direct lookup. The heads are: a primitive; the bare `any`, which covers every `any(..)`; `&T`, `&mut T`, `*T`, `*mut T`, `*own T`, and `[T]`; `[T; N]`; `simd(T, N)`; a named type applied to its parameters, as in `impl<T, A: type(Allocator)> Show for ListIn(T, A)`, where `?T` and `T!E` are `Option(T)` and `Result(T, E)`; an anonymous struct or union whose field types are parameters, as in `impl<A, B> Show for struct { A, B }` and `impl<X, Y> Show for struct { x: X, y: Y }`. An anonymous struct's or union's constructor is its field names in order, so `struct { x: X, y: Y }` and `struct { y: Y, x: X }` are different heads, as they are different types. Function types, pattern types, and the types of closures and of declared functions have no head, so no impl is written for them. Each impl parameter, origin parameters included, must appear in the type or in the trait’s arguments, as `T` does in `impl<T> Mul(Matrix(T)) for f32`, so that every use of the impl gives it a value. A place that only computes with it gives it none, as `N + 1`, `T::Item`, and the type function call `Pair(T)` (5.5.1) do.
- [6.2.3] **Completeness:** a trait impl defines every method and constant that has no default, and nothing the trait does not declare.
- [6.2.4] **Coherence:** two impls of one trait for one type constructor must differ somewhere inside their trait arguments: at some position, in the constructor, or in two constant values. `impl Mul(f32) for Vec2` and `impl Mul(Vec2) for Vec2` differ, as do `Mul([f32; 3])` and `Mul([i32; 3])`, and `Mul([u8; 3])` and `Mul([u8; 4])`. An impl parameter, or a value with one in it such as `N + 1`, overlaps everything in its place, so `impl<T> X(struct { T }) for S(T)` and `impl<T> X(struct { i32 }) for S(T)` conflict, as do `X(N + 1)` and `X(5)` for `S(N)`; the later impl is the error. There is no specialization (yet). The compiler's own implementations count as impls here.
- [6.2.5] **Who may write an impl.** A trait impl must be in the package that declares the trait, the one that declares the type, or one that declares a named type given to the trait as an argument, as the package of `Vec3` may write `impl Mul(Vec3) for f32`. In the last case, every parameter of the impl must appear inside that named type. A package that no other package depends on may also implement any trait for any type; making a package that does so a dependency is an error that names the impl, and `hexc check` warns of it when the package has no `main`. `Drop`, `Copy`, `Bits`, `Send`, and `Sync` are implemented only in the package that declares the type. An inherent impl is only in the package that declares the type. A type declared nowhere (a primitive, `str`, a reference, pointer, array, or slice, or an anonymous struct or union) belongs to no package, and an inherent impl for one is only in `core`. So two libraries never hold the same impl: each would have to depend on the other, and dependencies form no cycle (4.1.9).
- [6.2.6] **`where` on an impl** states facts about its parameters. The impl applies to a type only when they hold for it (7.4.4), and where they do not, no other impl is found, since no two could apply to one type (6.2.4).
- [6.2.7] **Impl methods.** A method of a trait impl has the trait method's signature with the trait's `Self` and parameters replaced: the same generic parameters, in order and of the same types, each comptime parameter at the same position among the parameters, and the same parameter and result types. So a call's arguments, comptime ones included, mean the same whichever impl the call reaches.
- [6.2.8] **Inherent names.** Two inherent impls for one type constructor must not declare the same name, whatever their bounds; the later one is the error.
- [6.2.9] **Which impls a use finds.** Code outside generic instances finds the impls of its own package and of the packages it depends on, directly or not. An instance of a generic item finds those of the whole program, so it means the same wherever it is made. Which traits are in scope (4.4.10) decides only whether `x.f()` finds a trait’s function, never which impl runs.

### 6.3 Kinds of type

- [6.3.1] A type is `Copy`, or it moves (section 10.3). A `Copy` value is copied when used; any other value is moved, and dropped when its owner goes away (section 10.4).
- [6.3.2] A named type becomes `Copy` through an empty impl, `impl Copy for Token {}`, which requires every field to be `Copy` and the type to have no `Drop` impl (10.3.3). Without one, it moves.
- [6.3.3] A type that contains a value that is not `Copy` (a field, element, payload, or capture) is not `Copy` either.
- [6.3.4] Built-in types are `Copy` as 10.3.3 lists, and an array, or an anonymous struct or union, is `Copy` when its parts are. `&mut T` never is.
- [6.3.5] `List(T)`, `String`, and `*own T` move. `Option(T)` and `Result(T, E)` are `Copy` when their parts are, through impls in `core`. Shared references, function values, and raw pointers are `Copy`. A closure is `Copy` exactly when all its captures are.
- [6.3.6] Inside a generic body, a `T` is moved unless its bounds promise `Copy`.

### 6.4 Core traits

[6.4.1] Each core trait is used by exactly one piece of syntax. Attributes say what a declaration is; traits say what syntax does with a value.

| Trait | Signature | Used by |
| --- | --- | --- |
| [6.4.2] `Add(Rhs)` and `Sub`, `Mul`, `Div`, `Rem`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr` | `const Output: type; fn op(a: Self, b: Rhs): Self::Output` | the binary operator, and its compound assignment, as `+=` (10.4.6) |
| [6.4.3] `Neg`, `BitNot` | `const Output: type; fn op(a: Self): Self::Output` | prefix `-`, `~` |
| [6.4.4] `Eq` | `fn eq(a: &Self, b: &Self): bool` | `==`, `!=` |
| [6.4.5] `Ord is type(Eq)` | `fn cmp(a: &Self, b: &Self): Ordering` | `<`, `<=`, `>`, `>=` |
| [6.4.9] `Call(Args)`, `CallMut(Args)`, `CallOnce(Args)` | `const Output: type; fn call(f: &Self, args: Args): Self::Output`, with `call_mut(f: &mut Self, args: Args)` and `call_once(f: Self, args: Args)` (10.14.4) | `f(args)` on a value |
| [6.4.10] `Default` | `fn default(): Self` | `take`, and `...` in literals (9.9.6) |
| [6.4.11] `Index(I) and IndexMut(I) is type(Index(I))` | `const Output: type; fn index(x: &Self, i: I): &Self::Output; fn index_mut(x: &mut Self, i: I): &mut Self::Output` | `a[i]` on types other than arrays and slices |
| [6.4.12] `Deref and DerefMut is type(Deref)` | `const Target: type; fn deref(x: &Self): &Self::Target; fn deref_mut(x: &mut Self): &mut Self::Target` | using a type as the one it stands for: fields, method calls, indexing, `*x`, and coercing `&T` to `&T::Target` (9.7.10) |
| [6.4.13] `Iterator` | `const Item: type; fn next(it: &mut Self): ?Self::Item` | `for` (9.11.5) |
| [6.4.16] `Hash`, with `Hasher` and `BuildHasher` | `fn hash<H: type(Hasher)>(x: &Self, h: &mut H)` | map keys (section 11.6) |
| [6.4.17] `Debug` | `fn debug(x: &Self, out: &mut Formatter): void!WriteError` | `{x:?}` |
| [6.4.18] `Copy`, `Bits`, `Send`, `Sync`, `Reflect`, `Sized` | markers | copies, safe raw-union reads and bitcasts, threads (section 10.13.10), reflection (7.2.7), and holding a value (5.2.16) |
| [6.4.20] `Drop` | `fn drop(x: &mut Self)` | dropping a value (section 10.5) |
| [6.4.24] `Attribute(T)` | a marker, with `Reflect` and `Sync` as its supertraits | `[[…]]` on something of the type `T` (4.6.9) |

[6.4.19] The method names are `add`, `sub`, `mul`, `div`, `rem`, `bit_and`, `bit_or`, `bit_xor`, `shl`, `shr`, `neg`, and `bit_not`. `Ordering` is `union Ordering { less, equal, greater }`.

[6.4.22] **`Clone`** is `trait Clone is type(Sized) { fn clone(x: &Self): Self; }`, for duplicating a value. No syntax calls it, and it has no link with `Copy`: a type that is `Copy` implements `Clone` only if an impl says so. `core` has impls for `Option(T)`, `Result(T, E)`, and `*own T` when their parts implement it. `base` has them for `String` and `Rc(T)`, and for `ListIn(T, A)` and `MapIn(K, V, S, A)` when their parts implement it.

[6.4.23] **No core trait asks for `Reflect`** (7.2.7) but `Attribute`, so a bound such as `T: type(Eq)` gives `==` and says nothing else of `T`.

### 6.5 Implementations for built-in types

[6.5.12] **Where they are written.** The impls of this section for floats, `bool`, `char`, `void`, `never`, `str`, references, pointers, arrays, slices, and vectors are ordinary impls in `core`. The compiler supplies only those of integers, anonymous structs (tuples included) and unions, closures, declared functions, and function types. There are 130 integer types, and no impl can name every type of the other kinds.

- [6.5.1] **Primitive arithmetic:** each integer and float type implements the arithmetic traits with itself as `Rhs` and `Output`, except that an unsigned integer type has no `Neg`; the integer types implement the bitwise traits the same way. A shift amount (`Shl`, `Shr`) may be any integer type, and the result has the left operand's type. `bool` implements `BitAnd`, `BitOr` and `BitXor`, but not `BitNot`.
- [6.5.2] **Comparisons:** integers, floats, `bool`, `char`, `void`, and `never` implement `Eq` and `Ord`. The one value of `void` equals itself. The operators on floats use IEEE comparison, so a NaN is unequal to every value, itself included, and unordered. `Ord::cmp` on floats uses the IEEE total order. `str` is `Eq` and `Ord` by its bytes, lexicographically, and `base` implements both for `String` the same way, so a `String` can be a map key.
- [6.5.3] **Comparisons by parts:** arrays, slices, and anonymous structs (tuples included) and unions implement `Eq` (and `Ord`) when their contents do. Arrays and anonymous structs compare in order, and slices by elements then length. Two anonymous unions are equal when they hold the same variant and equal payloads; between different variants the one listed first in the type is less, and between equal ones the payloads decide. The comparison operators on all of these compare part by part with the parts' own operators, so floats inside them compare by IEEE as above, while `Ord::cmp` on them uses the parts' `cmp`. Raw pointers implement `Eq` by every word: the address, and for a pointer to an unsized type the length or vtables after it too, so two pointers to one start with different lengths are unequal. `core` implements `Eq` and `Ord` for `Option` and `Result` in the same way, so `.none` is less than every present value.
- [6.5.4] **References:** `core` declares `impl<T: type(Eq)> Eq for &T`, the same for `Ord`, and both for `&mut T` and `*own T`, so comparing references or owning pointers compares their targets. `same` tells whether two references are to one place (7.7.17).
- [6.5.5] **Calls:** function values whose calls are safe implement `Call`, `CallMut`, and `CallOnce`, and a closure implements the ones its body allows (10.14.4). In `type(…)` and `any(…)`, a function type stands for a call trait: `type(fn(A, B): R)` is `type(Call(struct { A, B }, Output = R))` (6.1.6), `type(mut fn(A): R)` the same with `CallMut`, and `type(move fn(A): R)` with `CallOnce`. A type of your own implements the strongest of the three that it can, and the compiler supplies the weaker ones. A bound that leaves `Output` open, as `F: type(Call(struct { T }))` does, is called like any other, and the call's type is `F::Output`. A parameter's bound may name an earlier parameter's associated type, as `F` names `I::Item` in `impl<I: type(Iterator), F: type(Call(struct { I::Item }))>`.
- [6.5.6] **Default:** the integers and floats (`0`), `bool` (`false`), `char` (`'\0'`), `void`, and arrays, tuples, and other anonymous structs when their parts implement it, each part getting its own `Default::default()` in order. `core` also implements it for `Option(T)` (`.none`), and `base` for `ListIn(T, A)`, `String`, and `MapIn(K, V, S, A)` (empty). Anonymous unions do not implement it, and any other named type needs an impl.
- [6.5.7] **Hash:** the integers, floats, `bool`, `char`, `void`, `never`, and arrays, slices, and anonymous structs and unions whose contents implement it. Each writes what its `Eq` compares: a number as its bits, with `-0.0` written as `0.0`; `void` as nothing; an array or anonymous struct as its parts in order; an anonymous union as its tag, then its payload; a slice as its length, then its elements. `core` also implements `Hash` for `Option`, `Result`, `str`, `&T`, `&mut T`, and `*own T`, and `base` for `String`.
- [6.5.8] **Named types** implement exactly the traits that an impl gives them, structs and unions of every kind alike. So `==` on one needs an `impl Eq` (section 6.7), while a `match` on a union needs none. The only facts worked out for a named type are `Send` and `Sync` (10.24.1), and every type has `Reflect` (7.2.7).
- [6.5.11] **Clone:** the numbers, `bool`, `char`, `void`, shared references, raw pointers, and function values, each as a copy, and arrays, anonymous structs (tuples included) and unions, and closures, when their contents or captures implement it. Those clone each part in order, and a union its payload alone. `&mut T` is never `Clone`.
- [6.5.13] **Debug:** every type that `core` or `base` declares or that is built in, as 11.3.21 to 11.3.26 show it. An anonymous struct or union has it when its parts do.

### 6.6 Deciding whether a type implements a trait

A type implements a trait in one of four ways, tried in order:

1. [6.6.1] **A bound.** A generic parameter implements the traits in its bounds and their supertraits. A trait object implements a trait under the rule in section 8.4.
2. [6.6.2] **The Copy rule** of section 6.3.
3. [6.6.3] **The compiler** (section 6.5).
4. [6.6.4] **An impl** from the impl table, whose own bounds must hold.

[6.6.5] A trait with parameters may be implemented several times for one type, such as `Mul(f32)` and `Mul(Vec2)` for `Vec2`. The trait's arguments, as far as they are known, select the impl; exactly one must remain, and if several do, the arguments must become known through inference.

[6.6.6] **No circular proofs.** That a type implements a trait is proved only from facts proved without it. Where the proof needs the very fact it is to give, the type does not implement the trait.

### 6.7 Implementing a trait from a type’s fields

[6.7.1] The macro `derive` (section 7.10), above a struct or a union, writes an impl for each function in the list that it is given. Those of `core` go by the fields alone:

```
@derive([eq, hash, debug])
struct Extent { width: u32, height: u32 }

@derive([clone, default])
struct Pair(A: type, B: type) { a: A, b: B }
```

[6.7.2] An impl has the parameters of the type, with their bounds, and each type parameter has the trait as a bound too, and so has each associated type of one that a field names, as the `I::Item` of an `I: type(Iterator)`. So `Pair(A, B)` is `Clone` when `A` and `B` are. The impl is code that a person could have written: it uses `!=`, `Ord::cmp`, `Clone::clone`, and the like on each field, and a field that lacks what it needs is an error at the `@derive`, which names what is missing.

| Function | The impl that it gives |
| --- | --- |
| [6.7.4] `eq` | `Eq`: whether all fields are equal, or two unions hold the same variant with equal payloads. |
| [6.7.5] `ord` | `Ord`: the order of the first fields that differ, in declaration order. Of two variants of a union, the one declared first is less. |
| [6.7.6] `hash` | `Hash`: writes what the derived `Eq` compares. |
| [6.7.7] `clone` | `Clone`: a clone of each field. |
| [6.7.8] `copy` | `Copy`, which has no methods. It holds under the rules of 10.3.4. |
| [6.7.9] `default` | `Default`: the default of each field. No union can derive it, since nothing tells which variant is its default. |
| [6.7.10] `debug` | `Debug`: the output of 11.3.22 and 11.3.23. |

[6.7.11] A field of a packed struct is read before anything refers to it, so its type is `Copy`. Two values of an open union (5.3.8) are compared, ordered, hashed, and copied as their numbers. A raw union can derive only `copy`, since nothing tells which of its fields is there.

[6.7.13] **A clone of a raw pointer** is the same pointer. So a type that holds one, and frees what it points at in its `Drop`, must not derive `clone`: two values would free the same thing. Its `Clone` is written by hand. A `*own T` is no raw pointer, and its clone is a block of its own.

[6.7.12] **Deriving a trait of one’s own.** `derive` takes any `fn(Item): Tokens`, so a package that has a trait can have a function that implements it. `core::macros::impl_for(of, d, body)` gives an impl of the trait `of` for the type `d`, with the parameters and bounds of 6.7.2 and with `body` in its braces:

```
use core::macros::{fail, impl_for};

pub trait Component { fn name(): &'static str; }

pub fn component(d: Item): Tokens {
    name := match d.kind {
        .{ struct_item: s } => s.name,
        _ => fail("only a struct is a component"),
    };
    impl_for(quote { Component }, d, quote {
        fn name(): &'static str { $(name.text) }
    })
}
```

After it, `@derive([component])` works in every package that can name the function. The trait itself is found where the function is, so the package at the call does not have to name it.

[6.7.3] The impls that the compiler supplies (6.5.12) do what the derived ones do.

## 7. Generics and compile-time evaluation

[7.0.1] Type parameters and value parameters are one concept: a comptime parameter with a type. The bracket decides how a caller supplies it, and every generic item is compiled once per set of arguments it is used with.

Everything compile-time that generic code meets is one of three kinds:

- [7.0.2] **Symbolic.** A generic parameter, and anything that depends on one. A generic body knows it only through its bounds and declared types, and is checked once against them.
- [7.0.3] **Transparent.** Type constructors, associated types, and aliases (7.6.7). Each is substituted where it is written, so inference and trait solving see through it.
- [7.0.4] **Computed.** Type functions (section 5.5) and comptime arguments. Each is opaque until every generic parameter it depends on is known: generic code knows a computed type by its declared bound and a computed value by its declared type.

[7.0.5] **What waits for instantiation.** A generic body is checked once, at its definition (section 7.2), and what that check finds holds for every set of arguments. Only these are decided per set of arguments, each reported as its own rule says, an error inside a body followed by a note at the use that made the instantiation: the code that is checked with some parameters filled in (7.2.5), and with it the moves and borrows of the body that holds it (10.15.4); type functions, whose evaluation may trap or meet a limit, and whose result must meet its declared bound and name its origins (7.6.1, 7.6.2, 7.6.10, 10.15.11); constants and `comptime` values that depend on parameters, and the `comptime` blocks of types, whose evaluation may trap (7.5.2, 7.5.8); an alignment that depends on parameters (4.6.14); attributes computed for each instance, whose evaluation may trap (4.6.12); and the compiler's limits (section 12.5), which an instance may meet that its generic body does not. Nothing else in a generic item can fail for one set of arguments and hold for another. `<…>` and `(…)` parameters differ only in how a caller supplies them (section 7.1).

### 7.1 Parameters

```
fn max<T: type(Ord)>(a: T, b: T): T { … }     // <T> inferred from the arguments
fn zeros(comptime N: usize): [f32; N] { … }     // explicit comptime parameter
struct Matrix(R: usize, C: usize) { data: [f32; R * C] }
fn mul<R: usize, K: usize, C: usize>(a: &Matrix(R, K), b: &Matrix(K, C)): Matrix(R, C) { … }
```

- [7.1.1] **`<…>` parameters** are inferred at the call site. Written without a type, a parameter has type `type`, which promises nothing (5.6.10). They may be given explicitly: `max<f32>(1.0, 2.0)`. A parameter is always supplied from the delimiter it is declared in: the explicit list gives the `<…>` parameters, in order, and never a comptime `(…)` parameter, which only the call's arguments give. So `fn parse<T>(comptime vals: &[i32]): ?T` is called as `parse<Test>(&[1, 2])`, and `parse<Test, &[1, 2]>(…)` gives one explicit argument too many. An explicit list writes all the origins of its `<…>` or none of them, and origins left out are inferred: for `fn f<'o, T>`, `f<i32>` gives `T`.
- [7.1.2] **`(…)` parameters** are always supplied explicitly. One typed `type` or `type(…)`, or marked `comptime`, is evaluated at compile time.
- [7.1.3] **Type constructors** take their parameters in parentheses: `struct Grid(T: type, N: usize)`, used as `Grid(f32, 8)`.
- [7.1.4] **Bounds.** A type parameter's bound is its own type: `T: type(Add, Eq)` makes `T` a value of type `type(Add, Eq)`, a type that implements both traits, and `T: type`, or `T` alone, is any type at all (5.6.10).

### 7.2 Checking and inference

- [7.2.1] **A generic body is checked once, at its definition,** against its declared bounds. It may use only what its bounds provide.
- [7.2.2] **Inference** is unification without generalization of local bindings. A parameter is solved from argument and expected types; inference never solves through arithmetic, so a parameter that appears only inside an expression such as `N + M` must be fixed by another argument or given explicitly.
- [7.2.3] **Deferred checking.** A closure with a parameter whose type is neither written nor known from the expected type is not checked where it appears. It gets its type at once, with unknown parameter and result types; the rest of the function is checked, and uses of the closure fix those types as they fix any other. After the function's other code, the deferred closures are checked one at a time: the first, in source order, whose parameter types are all known by then is checked, and checking it may fix the types another one needs. When none is left whose parameter types are known, the first remaining one is checked as it stands, and its parameters are inferred from its body. Compile-time code that runs while the function is checked and reaches a deferred closure checks it first, as it stands. Deferral changes no program's meaning: it only accepts programs that need an annotation otherwise.

  ```
  double := |x| x * 2;          // checked once `x` is known
  n: i32 = double(21);          // fixes `x` and the result as `i32`
  mut p := .{ x: 1, y: 2 };      // checked once `p`'s type is known
  draw(p);                      // draw(p: Point) makes it a `Point`
  ```
- [7.2.4] **Integer and float literals** take their type from inference. One that nothing constrains is `i32` or `f64`. A literal written directly before `as`, with its `-` if it has one, takes the target’s type when that is one the literal can have, and must fit it (9.3.2): `5000000000 as i64` is an `i64`, and `300 as u8` is an error.
- [7.2.6] **Untyped numbers at a method call.** When a method is looked up on a value whose type is still an untyped integer or float literal's, the value first takes its default type, `i32` or `f64`, and lookup then runs on that type, its own functions and its traits alike: `m := 1.5; m.to_bits()` calls `f64::to_bits`, and `x := 21; x.twice()` uses `i32`'s impl of the trait. A method the default type lacks is an error, even when another integer or float type has it.
- [7.2.5] **Filling in parameters.** Some code depends on what its generic parameters are, and is not checked at the definition: a `comptime if`, `comptime for` or `comptime match` whose condition, items or matched value names one, also as an argument of something it calls or by a name that `comptime` declares (7.5.10); and a `comptime` match arm (9.12.16), `@field`, `@offsetof`, `@tagoffset`, `@construct`, `@destruct`, a tuple slice (9.7.9) or a spread (9.8.5) on a type that is one, or with a `Field` or name that depends on one; and a call with a compile-time argument that depends on one (7.6.4). For each instantiation it is checked with the arguments for all parameters filled in, but for type parameters without `Reflect`, which stay what their bounds say. An error found there is reported where it is, followed by a note at the use that made the instantiation. **A type parameter that such code depends on needs `Reflect` among its bounds** (7.2.7).
- [7.2.7] **Looking at a type parameter.** Every type has the marker trait `Reflect`, and no impl gives it. Generic code needs it among a parameter’s bounds, as in `T: type(Reflect)`, to look at the type itself: to describe it, name it, or compare it (`@typeinfo(T)`, `typename(T)`, `typeid(T)`, `@decls(T)`, `T == U`, and `T is K`), to match on it, or to reach into a value of it (`@field`, `@construct`, `@destruct`, and `@tag`; 7.8.7). So does code that depends on what the parameter is (7.2.5), as under a condition on its size. The same holds for a type that has the parameter in it, such as `List(T)`. A trait object tells what it hides only when it lists `Reflect` (8.6.2). Using `T` as a type needs nothing, and nor do the facts of a `where` (section 7.4). Its size and alignment need only what 5.2.16 says. So a function with a plain `T` can move, store, and drop one, and neither it nor any function it calls can find out what `T` is.

### 7.3 The `is` test

[7.3.1] `T is type(Copy)` or `T is Num` (for a constant `Num` of type `type`) gives a `bool`: whether the type satisfies the constraint. The right side must be a constraint; with a value or a range there, `is` makes a type (5.10). As a question, `is` may be used only in code that runs at compile time.

### 7.4 Where facts

- [7.4.1] A `where` on a function, struct, union, trait, or impl states **facts**: a bound of an associated type (7.4.2), that two types are one (7.4.3), or that one origin outlives another (10.9.4). The code relies on them, and each use has to meet them (7.4.4). Nothing else may stand in a `where`. The bound of a parameter is written where the parameter is declared, as in `T: type(Ord)`.
- [7.4.2] **`P: K`** in a `where`, where `P` is an associated type of one of the item's parameters or of `Self`, as `I::Item` or `Self::Item`, and `K` is a `type(…)`, gives `P` the type `K`, as `T: K` gives a parameter its type: `fn max(it: Self): ?Self::Item where Self::Item: type(Ord)` may compare items. `P` must be an associated type, since a parameter's own type is written where it is declared.
- [7.4.3] **`A == B`** between two types in a `where`, one of them an associated type of a parameter or of `Self`, makes them one type: with `where J::Item == Self::Item`, a `J::Item` is a `Self::Item`. Where the item is used, the two must have the same origins too, which the borrow checker checks.
- [7.4.4] **Where facts hold.** A fact holds inside the item whose `where` states it, a function, struct, union, trait or impl, and inside the items declared in it, such as an impl's or a trait's functions and associated types. Nowhere else: another item sees the associated types as its own `where` and its impl's or trait's give them. Where the item is used, its facts must hold for the arguments, as its parameters' bounds must: at a call of a function, or of a function of an impl or trait, and where a struct or union type is written with its arguments. An impl applies to a type only when its facts hold for it.

A condition on the arguments that the code does not rely on, such as an even length, is no fact. A function checks it in its body, by a `comptime if` (7.5.3) with an `@error` (7.7.24). A type checks it in a `comptime` block of its own (7.5.8), where a trap is a compile error:

```
fn even<N: usize>(x: [u8; N]) {
    comptime if (N % 2) != 0 { @error("even needs an even length"); }
}

struct Ring(T: type(Sized), N: usize) {
    items: [T; N],
    comptime { if N < 2 { @panic("a ring needs two slots"); } }
}
```

### 7.5 Compile-time code

- [7.5.11] **What is known.** A value is known when it is made only of what has its value before the code around it runs: literals, constants, statics that never change, functions, the type parameters and `comptime` parameters of the item, the names that `comptime` declares (7.5.10), the items of a `comptime for`, and the names of a `comptime match` and of a `comptime` pattern (9.12.16). An expression that declares locals of its own, as a block does, may use those too. Any other local or parameter is not known, also in code that runs at compile time, but its type is, by `@typeof`.
- [7.5.12] **Where a value has to be known.** Every expression has its type, and all code is chosen, before the code runs. So these take known values alone:
  - a type that is written, with the values in it, such as the length in `[T; n]` or `[x ** n]`;
  - the operand of `comptime`, the value of a `comptime` declaration, the condition of a `comptime if`, the items of a `comptime for`, and what a `comptime match` matches;
  - the `Field`, name, or tag that `@field`, `@offsetof`, and `@construct` take, and the arguments of `@decls` and `@decl`;
  - in run-time code, the arguments for type parameters and `comptime` parameters, and all those of a function that runs only at compile time (5.6.5). Code that runs at compile time may compute them (7.5.9).
- [7.5.13] **When a `comptime` form is needed.** An ordinary `for`, `if`, or `match` has a body that is checked once, with one type for each expression in it. A `comptime` one is for a body that is other code each time: where `@field(x, f)` has another type for each `f`, or where a branch is right for some types alone. It is also how run-time code goes through types and fields, which do not exist while it runs (5.6.4). A function that makes a type runs at compile time, where they are values, so an ordinary loop does there. An `if` whose branches are both right for every parameter needs only a condition that is computed, as in `if comptime (sizeof(T) == 4) { … }`.
- [7.5.1] **`comptime e`** computes `e`, which has to be known, before the code around it runs. It binds like a unary prefix, so `comptime (a / b)` computes a whole expression. It says the same in code that runs at compile time. Without it that code computes `e` as it runs, and `e` may use its locals.
- [7.5.2] A `comptime` value is computed on its own and read like a constant. A value that depends on generic parameters is computed once per instantiation.
- [7.5.3] **`comptime if cond { … } else { … }`** takes a `bool` condition, never a binding condition, and an `else if` after it is comptime too. Only the branch taken is checked and lowered. When the condition depends on generic parameters, the `if` takes its type from context, and without one it is `void`, and cannot give its value to a local or to an operator.
- [7.5.4] **`comptime for x in items { … }`** iterates an array, a reference to an array or slice, or a `Range` or `RangeInclusive` of an integer type, computed at compile time. Its pattern is one immutable name or `_`, holding the item as a compile-time value. The body is checked and lowered once per item, within the limit of 12.5.8. `break` leaves after the last copy, `continue` goes to the next, labels work, and `break value` is not allowed.
- [7.5.6] **`comptime match x { … }`** computes `x` at compile time and takes the first arm whose pattern and guard match it, with the same patterns and guards as a run-time `match`, computed at compile time. Only that arm is checked and lowered, and it is the whole expression, typed as `comptime if` is. Its bindings are immutable, holding what they match as compile-time values, as a `comptime for` item does, so `comptime for f in s.fields` works on a binding `s`; a `mut` binding is an error. The arms must cover every value of `x`'s type, as a run-time `match`'s must. When `x` or a guard depends on generic parameters, the match is decided for each instantiation (section 7.2): `comptime match @typeinfo(T) { TypeInfo { struct_type: s } => …, _ => … }`. A mistake in an arm is then found only where an instantiation takes it. So to give a value a name, declare it (7.5.10), since the code after that is checked at the definition.
- [7.5.5] **`comptime { … }`** is a block evaluated at compile time.
- [7.5.10] **`comptime x := e;`** computes `e` at compile time, and `x` stands for the value until its block ends. `comptime x: T = e;` gives the type, and any pattern that always matches may declare several names. It may stand in any body.
  - `e` has to be known (7.5.11), and `x` then is, so it may stand wherever a known value has to (7.5.12). Anywhere else it is read as a constant is, a fresh copy at each use.
  - `x := comptime e;` also computes `e` at compile time, but declares an ordinary local that starts with the value. It may be `mut`, it is not known, and in run-time code it cannot hold a type.
  - `x` never changes, so `mut` is an error. Declaring the name again gives it another value from there on.
  - It is computed once, or once for each set of arguments when it depends on generic parameters, whether or not anything uses it.
  - In generic code the statements after it are checked at the definition, as they are with a `comptime` parameter. When `e` is what a type may hold (7.6.11), `x` is the same as `e`: after `comptime n := count(T);`, `[u8; n]` and `[u8; count(T)]` are one type. The value of any other `e` that depends on parameters is known only to be itself, and a type to have the bounds that it is declared with, as in `comptime F: type(Sized) = fields_of(T)[0].ty;`.
  - Each copy of the body of a `comptime for` declares its own names, which end with the copy. So `comptime total := total + 1;` in one changes nothing outside of it, and a loop that builds up a value goes in a function that is called at compile time.
- [7.5.7] **Computed types.** Where a type is written, any known expression whose value is a type may stand (7.5.11): a name, or a field, element, `catch`, call or block over known values, such as `f.ty` or `s.fields[0].ty`. It is computed there. So may any known expression for a value in a type, as in `[u8; TABLE.len()]`. One that depends on a generic parameter has to be a call of a function (5.5.3, 7.6.11) or a name that `comptime` declares, unless it is inside code that is checked with that parameter filled in (7.2.5).
- [7.5.9] **Types of computed types.** In code that runs at compile time, `?t`, `t!e`, `*t`, `*mut t`, `*own t` and `[t; n]` also make a type when `t`, `e`, or `n` is a value that the code computes, such as a local or `s.fields[i].ty`. A type that they hold by value must have a size. `&t` and `[t]` mean what they mean for any value: a reference to `t`, and an array with one element. So does `*t` when `t` is a pointer. A type that is written out is read as a type instead: `[i32]` is a slice type and `&[i32]` a reference to one, where `&[t]` refers to an array that holds the one type `t`. The array for `i32` is `[i32 ** 1]`.
  - It may also compute what a call elsewhere has to know: the arguments of a type constructor or an alias, and those for the compile-time parameters of a function, as in `List(t)`, `Map(K, t)`, `sizeof(t)`, and `Field::def(name, t)`. A parameter that is a value takes any that a constant could hold (7.6.5). `@typeinfo(t)` and `t is type(K)` ask about such a type too.
  - What the call is of is found as it runs, and it is an error there when an argument does not meet the bounds of its parameter.
  - Every expression has its type before the code runs. So the type of what a function gives, or of another of its arguments, must not depend on an argument that the code computes, and a computed type cannot be the declared type of anything. A name that `comptime` declares can (7.5.10).
- [7.5.8] **A `comptime` block on its own.** `comptime { … }` may also stand in a module, among its items, and in a named struct or union, among its fields. It is there to check something: when it traps or reaches an `@error`, the program does not compile. It gives `void`, declares nothing, and has no attributes and no `pub`. It is part of no signature, so code that uses the type may not rely on what it checks.
  - One in a module runs once.
  - One in a type is checked once, with the type's parameters (section 7.2), and runs once for each set of arguments that the program needs a layout for, as it does for a value of the type and for an `sizeof` of it. A pointer to the type needs none. The layout is known by then, so the block may use `sizeof(Self)`. A type without parameters has one set of arguments, and its blocks run also when nothing uses it.

```
struct Header { kind: u32, size: u32, at: u64 }

comptime { if sizeof(Header) != 16 { @panic("the header has 16 bytes"); } }

fn sum<T: type(Reflect)>(x: &T): i32 {
    comptime fields := (@typeinfo(T).struct_type catch @panic("this takes a struct")).fields;
    comptime n := fields.len();
    mut all: [i32; n] = [0 ** n];
    comptime for i in 0..n { all[i] = @field(x, fields[i]) as i32; }
    mut sum := 0;
    for v in all.iter() { sum += *v; }
    sum
}

fn Columns(T: type(Reflect)): type {
    comptime fields := (@typeinfo(T).struct_type catch @panic("this takes a struct")).fields;
    comptime n := fields.len();
    mut columns := [Field::def("", void) ** n];
    for i in 0..n { columns[i] = Field::def(fields[i].name, [fields[i].ty; 64]); }
    struct_of(&columns)
}
```

### 7.6 Compile-time evaluation

- [7.6.1] Compile-time code runs under the same semantics and memory model as run-time code. A trap during compile-time evaluation is a compile error.
- [7.6.2] Evaluation is limited in steps, nested calls and memory (section 12.5). Allocating past the memory limit traps with code 5, as running out of memory does at run time.
- [7.6.3] Raw pointers work at compile time as at run time, with every use checked (10.25.4). An address is not known then, so converting a pointer to an integer and `ptr_from_addr` are compile errors when evaluated. Foreign functions and assembly are not available at compile time, and calling or reaching one is an error there. So `print` is too, and compile-time code uses `note` (7.7.43). Allocation is available, from the compiler's comptime heap (10.20.9).
- [7.6.4] **Comptime arguments** are known where the call is checked (7.5.12), but for those that code computes while it runs at compile time (7.5.9). They may depend on generic parameters, as in `count(@typeinfo(T))`, and are computed per instantiation. The call is then checked there too (7.2.5). Its type is the result type of the function when that names none of its parameters, and otherwise comes from context.
- [7.6.5] **Comptime parameters of any type.** A `comptime` function parameter such as `fn Make(comptime info: TypeInfo): type` may have any type. Its argument is a value that a constant could hold; each use of the parameter is a fresh copy of it, as a use of a constant is (10.18.5). Arguments are compared by what they hold, and through shared references by what those refer to, so two calls with equal values share one instance. What is reached through a `&mut` or a raw pointer, or may change behind a shared reference (10.19.1), is compared by where it is.
- [7.6.6] **Constants.** `const NAME: T = e;` computes `e` once at compile time. Each use is a fresh copy of that value (10.18.5). Only a trait's constant may leave out `= e`, for its impls to give. A constant may name other constants, but not depend on itself.
- [7.6.7] **Aliases.** `const NAME(params): T = e;`, where `T` is `type` or `type(…)`, is an alias with type-constructor parameters, as in `const Map(K: type, V: type): type = MapIn(K, V, DefaultHasher, Global);`. Its value is any type that may be written where the constant is (7.6.8, 7.5.7). A constant of any other type takes no parameters: a value that depends on some is given by a function called at compile time, as `comptime bounds<i8>()`. Only module-level constants take parameters that are not origins. A use names every argument, as in `Map(K, i32)`. The value is checked once at the definition against the parameters' bounds, like a generic body.
- [7.6.8] **Aliases are transparent.** The value of an alias is substituted wherever it is used, in generic code too, so `Map(K, i32)` in a generic signature is `MapIn(K, i32, DefaultHasher, Global)` to inference, and `const W(T: type): type(Copy) = i32;` makes `W(T)` an `i32` there, not only a `Copy` type. A type expression is built only from primitives, parameters, named types applied to arguments, `&T`, `&mut T`, `*T`, `*mut T`, `*own T`, `?T`, `T!E`, `[T]`, `[T; N]`, `str`, `simd(T, N)`, pattern types `T is S`, `any(…)`, `fn(…)` types, anonymous `struct` and `union` types, `type(…)` constraints, associated types, calls of type functions, and other constants of type `type`. Used as a path without arguments, as in `Map::new()`, an alias takes inference variables for its parameters, as a generic type does. An impl head written through one must still come out as a type constructor applied to distinct parameters (section 6.2). An alias whose value is a `type(…)` names a set of bounds: with `const Number: type = type(Copy, Ord, Eq);` and `const Summable(R: type): type = type(Copy, Add(R));`, `T: Number` is `T: type(Copy, Ord, Eq)` and `T: Summable(T)` is `T: type(Copy, Add(T))`, the parameter being bounded among the arguments. Among the traits of `any(…)`, of `type(…)`, or of a supertrait list `is type(…)`, such a constant stands for its traits: `any(Number, Debug)` is `any(Copy, Ord, Eq, Debug)`. A constant whose value is not a `type(…)` is not a trait there.
- [7.6.9] **Type functions** are run once per set of arguments, compared by what they hold, and once for all origins in them (10.15.11). In generic code the result stays opaque until its arguments are known, or while one is hidden there, as the type behind a `some(…)` is (section 8.7). It implements the traits of its declared bound, as in `fn Wide(T: type): type(Copy) { … }`.
- [7.6.10] **Declared bounds are checked.** A type value may go where a constraint `type(…)` is expected, as the value of an alias or type function declared with one. A type written directly there, including in each branch of an `if`, must satisfy the bound at the definition, in terms of the parameters' bounds: `const Plain(T: type): type(Copy) = T;` is an error. Any other is checked once it is computed, where it is used as a type: as the result of a function, the value of a constant, or the argument for a parameter. An unmet bound of a function is an error at its name, with a note at the use. The bound of a type function names no origin, since the code sees none (10.15.11).
- [7.6.11] **Computed values in generic types.** A value in a type that depends on a parameter is made of parameters and constants with the integer operations (5.4.2, 5.4.3), of calls of functions, such as the `sizeof(T)` in `[u8; sizeof(T)]` or `round_up(N)`, and of associated constants, `T::N` or `Self::V`. Anything else goes in a function. A call gives a value for each parameter of its function, those in `<…>` included, and the function is neither `unsafe` nor foreign. In generic code a call and an associated constant stay opaque until their arguments are known. Two of them are the same when they are of one function or constant with the same arguments, wherever each is written: the `sizeof(T)` in a function's return type is the one in its body, and the return type of `g<P(U)>` holds a caller's own `sizeof(P(U))`. Two different functions give different values even when they always compute the same. At a call whose generic arguments are inferred, the value is computed once they are known, so `a: [u8; 4] = g(x)` with an `i64` `x` is an error.

### 7.7 Functions that the compiler supplies

[7.7.1] These functions are declared in `core`, which has the compiler supply what they do. Most are in the prelude, where they are functions as any other: they may be function values, and a program may declare its own `swap`. The rest do what no function can: they take a place, a declaration, or something that is not evaluated, or they look at where they are written. Those are called as `@name(…)`, and only so. Their names are bound nowhere, and they are no function values. The ones marked `#[special]` are typed by the checker itself.

| Function | Meaning |
| --- | --- |
| [7.7.3] `replace(p, x)` | Stores `x` in `*p` and returns the old value. |
| [7.7.4] `swap(a, b)` | Exchanges `*a` and `*b`. |
| [7.7.5] `take(p)` | `replace(p, T::default())`, for `T: type(Default)`. |
| [7.7.8] `sizeof(T)`, `alignof(T)` | The size and alignment of `T` in bytes, as `usize`. |
| [7.7.9] `@typeinfo(T)` | The description of `T`, a `TypeInfo` value, as seen where it is written (section 7.8). |
| [7.7.10] `typename(T)` | The name of `T` as diagnostics write it, as `&str`. A type that an alias of its own module gives is written through the alias with the fewest arguments, so `ListIn(i64, Global)` is `List(i64)`. |
| [7.7.11] `@field(x, f)` | Special. The field of `x` that the `Field` `f` describes, read exactly as `x.name` would be: through references, as a place, and as an optional for a union field, so `&@field(u, f)` is a `?&T` (9.7.3). For a union, `f` may also be a compile-time tag (7.8.19). Access follows 7.8.7. `f` may also be a compile-time `&str`: `@field(x, "pos")` is exactly `x.pos`, visibility included. |
| [7.7.12] `@typeof(e)` | Special. The type of `e`, which is never evaluated. Usable wherever a body writes a type or a comptime value, but not in signatures. |
| [7.7.13] `@tag(x)` | Special. Which variant of a union value is active, as a value of the union’s tag type: the anonymous union of the same variants in the same order, each `void`. For a `union { circle: f32, empty }` that is `union { circle, empty }`. The tag of an anonymous all-void union is the value itself. An open union (5.3.8) is an error, since its value may be no variant; `x as B` gives its number. |
| [7.7.14] `@tagname(x)` | Special. The name of a union’s active variant, as a `&str` in static data. |
| [7.7.15] `@fmt("…")` | A macro of `core` (section 7.10). A value that shows the text of a format string, for `write`, `format`, or `print` (section 11.3). |
| [7.7.18] `typeid(T)`, where `T: type('static)` | The `TypeId` of `T` (7.8.15). |
| [7.7.19] `layout(T)` | The size and alignment of `T`, as a `?Layout` (10.20.1), ready to pass to an allocator. It is `.none` when `T` takes no memory. |
| [7.7.20] `@offsetof(T, f)` | Special. The byte offset in `T` of the field `f` describes, as `usize`; for a union variant, the payload offset. Access follows 7.8.7. |
| [7.7.21] `int_of(signed, bits)`, `struct_of(fields)`, `union_of(fields)`, `tuple_of(types)` | The integer type of that sign and width, and the anonymous struct, union, or tuple of those parts (7.8.14). |
| [7.7.22] `@decls(x)` | The declarations of a module, a named type or a single-trait constraint (7.8.10). |
| [7.7.23] `@decl(x, d)` | Special. What the path `x::name` would be, for a `Decl` `d` of `x` (7.8.13). |
| [7.7.24] `@error(msg)` | Special. A compile error with the compile-time `&str` `msg`, at the call, whenever the call is checked: never in a branch a `comptime if` does not take, and, inside code that is checked with parameters filled in (7.2.5), once for each instance that checks it, with a note at the use that made the instance. An instance computed at compile time reports it at that use. Its type is `never`. |
| [7.7.25] `@construct(T, fields, values)` | A new `T` built from the tuple `values`, matched in order to the `Field`s in the compile-time `fields` (7.8.18). |
| [7.7.26] `leak(x)` | Ends `x` without running anything for it or anything inside it (10.6.1). |
| [7.7.27] `@raw(p)`, `@raw_mut(p)` | Special. A `*T` or `*mut T` to the place p, made without creating a reference (10.21.5). |
| [7.7.28] `bitcast(T, x)` | The bytes of x as a T, which must have the same size; requires unsafe unless both types are Bits (10.17.15). |
| [7.7.29] `ptr_from_addr(a)` | A `?*T` for the address `a`, with the provenance of an exposed allocation, `.none` for 0 (10.21.9). |
| [7.7.30] `unreachable()`, `assume(c)` | Unsafe. Reaching unreachable, or assume with c false, is undefined behaviour (10.21.14). |
| [7.7.32] `@tagoffset(T)` | Special. The byte offset of the tag of the tagged union T, as usize. Access follows 7.8.7. |
| [7.7.33] `@embed(path)` | The bytes of the file at the compile-time path, relative to the file that holds the call, as a `&'static [u8]` in static data. The file becomes an input of the package’s build. |
| [7.7.34] `expect(cond, value)` | cond, with the hint that it is usually the compile-time bool value; the code generator lays out branches for it. It changes no result. |
| [7.7.35] `prefetch(p)` | Asks the processor to bring the memory at the raw pointer p into cache. It never reads through p, so any address is allowed, and it does nothing on targets without a prefetch instruction. |
| [7.7.36] `splat(x)` | A vector whose every lane is x. Its type comes from the expected type, which must be a simd(T, N) with x a T. |
| [7.7.40] `@panic("…")` | A macro of `core` (section 7.10). It traps with code 6, and has as the message the text of the format string (11.3.1), as in `@panic("no player {id}")`. Of a text with a piece in it, the first 512 bytes are shown. Its type is `never`. It is how a program or a library traps on purpose; every other code belongs to a check of the language, or to a library that finds the same thing wrong (12.1.1). In code run at compile time, it is a compile error with the message. `core::trap::panic_with(message)` does the same with a `&str`. |
| [7.7.44] `@assert(cond)`, `@assert(cond, "…")` | A macro of `core`. It panics when `cond`, a `bool`, is false: with the text of the format string, as `@panic` does, or without one with `assertion failed: ` and the condition as it is written. It is checked in every build, as every other check of the language is. In code run at compile time, a failure is a compile error, so `comptime { @assert(sizeof(Header) == 16); }` checks it when the program is compiled. |
| [7.7.45] `@assert_eq(a, b)` | A macro of `core`. It panics when `a == b` is false, and shows both as they are written and what their values are. Each is computed once. Both are of one type, which implements `Eq` and `Debug`. |
| [7.7.41] `@destruct(x)` | Special. Ends `x` without running its type’s `drop`, and gives its fields as an anonymous struct, tuple, or union (10.5.9). |
| [7.7.42] `alloc(x)` | Moves `x` into a heap block of its own and gives the `*own T` that owns it (10.20.7). |
| [7.7.43] `note(value)` | Code that runs at compile time has the compiler show `value`, which may be of any type that implements `Format`, as a note that names the line of the call. At run time it evaluates `value` and shows nothing. |

[7.7.16] `@tag` and `@tagname` look through any number of references.

[7.7.17] `same(a, b)` is whether the references `a` and `b`, of one type, refer to the same place: the same address, and for a slice or `str` also the same length. For a trait object it compares the data address alone, since the same object may carry different vtables. Values with no size may share an address, so `same` of two references to them may be true. `==` on references compares what they refer to (section 6.5.4).

### 7.8 Reflection

```
fn write_fields<T: type(Reflect)>(out: &mut Writer, x: &T) {
    comptime for f in (@typeinfo(T).struct_type catch @panic("this takes a struct")).fields {
        out.write(f.name);
        out.write(@field(x, f));
    }
}
```

- [7.8.1] `@typeinfo(T)` gives a `TypeInfo` by value. `TypeInfo` is a `core` union with one variant per kind of type: `primitive`, `struct_type`, `union_type`, `array_type`, `slice_type`, `optional_type`, `ref_type`, `raw_type`, `own_type`, `fn_type`, `any_type`, `some_type`, `simd_type`, `pattern_type`, `str_type`, `foreign_type`, `type_type` and `module_type`. A struct, tuple or closure is a `struct_type`, as are `List(T)` and `String`. `Option(T)` is an `optional_type`, and `Result(T, E)` a `union_type` as any named union is. The type of a declared function is a `fn_type` that describes its signature.
- [7.8.2] A description covers `T` alone. Every type it mentions (a field's type, an element, a pointee, a parameter, a result) appears as a type value, not as another description. Sizes, alignments, and offsets are not part of a description (7.7.19, 7.7.20, 7.7.32), apart from the bit offsets and widths of a packed struct’s fields, which its declaration fixes (5.8.7). `TypeInfo` and the structs it holds are declared in `core`, the one place their shape is written down.
- [7.8.3] **Privacy:** `@typeinfo` lists only the fields visible where it is written, and `@decls` only the declarations (7.8.10).
- [7.8.5] `StructInfo.hidden` and `UnionInfo.hidden` count the fields a description leaves out under 7.8.3. For a tagged union `hidden` is always 0: its variants have no visibility of their own (4.3.9), so all are listed, also where the union itself cannot be named. A `UnionInfo` also gives the type the union stores its tag as, whether it is open (5.3.8), and for each of its fields the value of that variant’s tag.
- [7.8.6] A named type’s `name` is the canonical path of its declaration, without arguments, as canonical names write it (12.3.1; an item of the prelude without its path): `Option`, `game::Health`. Its `args` list the arguments in parameter order: a type argument as `ty`, any other as `value`, holding its bits. Anonymous types, tuples and closures have the name `""` and no arguments. `typename(T)` gives the name diagnostics use, with arguments (7.7.10).
- [7.8.7] **Field access.** Every `Field` records the type it belongs to and its position there. A `Field` taken from a description of `T` gives `@field`, `@offsetof` and `@construct` access to that field of `T` wherever it is passed, whatever the field's visibility. `Field::def(name, ty)` makes a `Field` that belongs to no type; used on a value, it names a field by name, with the visibility rules of `x.name`. Nothing else grants access to a field. A `Field` from a description whose name or type was changed no longer names a field, and one made by `Field::def` must give the field's type. A use whose `Field` depends on a generic parameter, or whose value is of a type parameter, is checked with that parameter filled in (7.2.5).
- [7.8.8] `type_type` and `any_type` hold a `ConstraintInfo`, which lists one `TraitInfo` per trait in canonical order (8.1.3). A plain `type` and a bare `any` list none.
- [7.8.9] A `TraitInfo` gives the trait’s canonical `name`, its `args`, its supertraits as constraint type values (`type(S)`) with the trait’s arguments in place of its parameters, as `decls` its items visible where the description is written, listed from the constraint `type(K(args))` as `@decls` lists them (7.8.10), and its `attrs`.
- [7.8.10] `@decls(x)`, for an `x` computed at compile time (for each instance when it depends on generic parameters), lists the declarations visible where it is written, in declaration order; any other `x` is an error:
  - for a module, the items declared in it, those of its `extern` blocks among them, but not the names it brings in with `use`. The modules that are files of their own (4.1.2) come last, by name;
  - for a named type, the items of its inherent impls whose bounds and `where` facts hold for its arguments, impls in declaration order;
  - for a constraint `type(K)` with exactly one trait, the items of `K`.
- [7.8.11] A `Decl` gives a `name`, a `kind`, its `attrs`, and, private to `core`, what it was listed from and its item. Its `kind` is a `DeclKind`. A type in one is `.none` where it depends on a parameter: one that the item takes, or the `Self` of a trait:
  - `func` holds a `FnDecl`;
  - `constant` holds its type, or `.none`;
  - `static_decl` holds its type;
  - `type_decl` holds the type, or `.none`, as for a type constructor and for an associated type of a trait;
  - `module_decl` holds the module value;
  - `trait_decl` holds `type(K)`, or `.none`.
- [7.8.12] A `FnDecl` is `generic` when the function has `<…>` or comptime parameters, or is a trait method described through its trait, where `Self` is unknown. A generic `FnDecl` gives its parameters’ names, comptime markers, and attributes, with every `ty` and `ret` `.none`. `is_unsafe` says whether a call needs an `unsafe` block. Each parameter is a `Param`: its `name` (`""` for a pattern that is not a single name), `is_comptime`, `ty` and `attrs`. The `Decl` of a type constructor carries no `attrs`: each instance’s description lists them (7.8.16).
- [7.8.13] `@decl(x, d)` requires `d` to be a `Decl` listed from `x` and not changed since; one is found by name among `@decls(x)`. A `Decl` listed from `x` gives access to its item wherever it is passed, as a `Field` does (7.8.7). The call stands for the path `x::name`: it is called and given arguments as the item is, `@decl(m, d)<i32>(x)` or `@decl(m, d)(u8)`, it is a place when the item is a static, and it stands where a type is written when the item is one. Only `::` and a struct literal's `{` do not go on from it; a `const` gives a type a name first. For a trait it is an error, since its constraint is in `trait_decl`.
- [7.8.14] **Making types.** `int_of(signed, bits)` is the integer type with `bits` bits, from 1 to 64. `struct_of(fields)` and `union_of(fields)` are the anonymous struct and union with the name and the type of each `Field` in `fields`, a `&[Field]`, in that order. `tuple_of(types)` is the tuple of the types in `types`, a `&[type]`. They are ordinary functions, so code that runs at compile time may compute what it gives them. The result is structural: the same parts give one type, which is also the one written by hand.
  - It is an error when `bits` is out of range, when a name is no identifier or is listed twice, or when a part has no size.
  - Which type a `Field` belongs to is not looked at, so one of a description can be passed on, or changed first. The fields that a description hides (7.8.5) are not in its `fields`, so they are not in the result either.
  - No function makes a named type, since only its declaration does. Every other type is written as one, of parts that may be computed (7.5.7, 7.5.9).
- [7.8.15] `typeid(T)` is the 64-bit hash of `T`’s canonical name (12.3.1), the same at compile time and at run time, and changes only when that name does. Two types of one program with one id are an error. `TypeId` implements `Copy`, `Eq`, `Ord`, `Hash` and `Debug`, and orders by its bits.
- [7.8.16] **Attributes.** The `attrs` of a struct’s, a union’s, or a trait’s description, and of a `Field`, a `Decl`, or a `Param`, is an `Attrs`: its `all` lists one `Attr { ty, value }` for each attribute in source order, with the type of its value and a reference to the value as an `any(Reflect, Sync)`. `attrs.find(A)` gives the first attribute of the type `A` as a `?&'static A`, and `attrs.has(A)` tells whether there is one. A `Field` made by `Field::def` has none.
- [7.8.17] A description, or a list of declarations, depends on where it is written, and as a compile-time argument it is compared by what it holds (7.6.5).
- [7.8.18] `@construct(T, fields, values)`: for a struct `T`, `fields` lists each field of `T` exactly once, in any order; for a union `T`, exactly one field, which selects the variant built. Each element of `values` goes to the field at the same position, coerced to its type, so the lengths must match, and each `Field` must give access under 7.8.7. Elements are evaluated in order, as a struct literal’s fields are (9.1).
- [7.8.19] **Naming a variant by its tag.** Where `@field`, `@offsetof` or `@construct` takes a `Field` of a union, it also takes a compile-time value of the union’s tag type (7.7.13), or of the union itself when it is an all-void union. The value names that variant, with the visibility rules of `x.name`: `&@field(u, t)`, and `@construct(U, .{ t }, .{ v })`.
- [7.8.20] **Pattern types.** A `PatternInfo` has the type that the pattern type is on as `base`, and the ranges of its set as `ranges`, in order, with no value in two of them and none that touch. Each has its `first` and its `last` value as the bits of an `i64`, so `r.first as u8` is that of a `u8`.

### 7.10 Macros

[7.10.1] A **macro** is a function that writes code: its result is `Tokens`. It runs while the program is compiled, and what it gives takes the place of its call. Nothing marks one, so it is private, public, or in another package as any function is. `@name(…)`, or `@path::name(…)`, runs it there. Without the `@`, it is the call of any function, and gives the code as a value, so macros are made of functions. Calling a function that gives anything else with `@` is an error.

```
/// `x`, and no more than `top`
fn limited(x: Tokens, top: Tokens): Tokens {
    quote { { value := $x; if value > $top { $top } else { value } } }
}

fn damage(hits: i32): i32 { @limited(hits * 3, 100) }
```

[7.10.2] **Macros and reflection.** Reflection (section 7.8) reads types, which are there once the program is whole. A macro writes what the program is made of, so it comes first, and it reads code: it is given what is written, and no types of it.

[7.10.3] **What a macro is given** goes by the type of each parameter, whatever its name or its place:

| Type | What is given |
| --- | --- |
| `Tokens` | An argument as code: one expression or type. It is not evaluated, and each place it is put in evaluates it there. |
| `Text` | An argument that is a string literal, as it is written. |
| `Source` | What is between braces after the call, as in `@query { … }`: any tokens of Hexlang whose brackets match. |
| `Item` | The declaration that the call stands above (7.10.5). |
| any other | The value of an argument, computed at compile time. |

A macro has at most one `Source` and one `Item`, which are no arguments. A call gives the others in their order.

[7.10.20] **What a call may leave out.** A parameter that is a `?Tokens` or a `?Text` is given `.none` when the call has no argument for it, and otherwise what a `Tokens` or a `Text` is. Such parameters come after all others that are arguments: with `fn assert(condition: Tokens, text: ?Text): Tokens`, both `@assert(x)` and `@assert(x, "why")` are right.

- [7.10.4] **Where a call stands.** A call may be an expression, a type, a pattern, a statement, or a declaration of a file, a module, an impl, or a trait, and what the macro gives is read as that. As a statement it may give any number of them, and they are then in the block that the call is in. As a declaration it may give any number of them, or none.
- [7.10.5] **Above a declaration.** Among the declarations, a call with a `;` after it stands alone. One without is above the declaration that follows, among its attributes, and its macro has an `Item`. The declaration stays as it is written, and what the macro gives is added after it: a macro above a declaration only adds. Of several calls above one, each is given the declaration alone, without the others. A declaration in a function can have calls above it too.
- [7.10.12] **Changing a declaration.** A macro that replaces one is given it in braces, and gives it back as it should be:

```
@counted { fn work(n: i32): i32 { n * 2 } };

/// The function in the braces, which counts its calls
fn counted(s: Source): Tokens {
    mut d := s.reader().item();
    mut f := match d.kind {
        .{ fn_item: f } => f,
        _ => fail("only a function can be counted"),
    };
    body := f.body catch fail("the function needs a body");
    f.body = quote { { discard(CALLS.fetch_add(1, .relaxed)); $body } };
    d.kind = .{ fn_item: f };
    quote { $d }
}
```

- [7.10.6] **`quote { … }`** gives the tokens in its braces as `Tokens`. They may be any tokens whose brackets match, since only what a call gives in the end has to be right where it stands. `quote` is an ordinary name anywhere but before a `{`. In it:

| Form | Meaning |
| --- | --- |
| `$name`, `$(expr)` | Puts in the value of a variable of the macro, or of an expression, when the macro runs. |
| `$for pattern in expr { … }` | An ordinary `for` of the macro. What is in the braces is given once for each item. |
| `$if condition { … } $else { … }` | An ordinary `if` of the macro, whose condition may bind. `$else` may be left out. |

- [7.10.7] **What can be put in:** a value of a type that implements `core::macros::Code`, as `Tokens`, `Name`, `Text`, `Source`, `Token`, `Item`, and `ItemKind` do; a `&str`, a `bool`, an integer, a float, or a `char`, as a literal; and a reference to any of these. Anything else is an error where the macro is called.
- [7.10.13] **What is put in stays whole.** When what a `$` puts in is one expression, it stays one, whatever is around it: with `1 + 2` as `$x`, `$x * 3` is 9. So it is for a type. Anything else is just its tokens.
- [7.10.8] **Names.** A name in a `quote` means what it means where the quote is written, private items among them. It is, in this order, what the quote itself declares, what a quote around it declares, and what the module of the quote has. It never means something at the call. What `$` puts in keeps the meaning that it has where it was written, so the `hits` in `@limited(hits * 3, 100)` is the caller’s, even if the quote declares a `hits` of its own.

```
/// `x` twice, where `x` is computed once
fn twice(x: Tokens): Tokens { quote { { value := $x; value + value } } }

fn f(value: i32): i32 { @twice(value + 1) }   // the `value` of `f`, and not that of the macro
```

- [7.10.14] **Names that are made.** `Name::new(text)` is a name as if it were written at the call, so it can declare what the caller then uses. `Name::fresh(text)` is a name that nothing else has. Two quotes that are to share a variable, where neither is in the other, both put in one fresh name. An item that a quote declares is an item of the module that the call is in, as any other there. A variable that it declares is seen only by that quote, and by those in it.
- [7.10.15] **What can be used.** Code that a macro gives can use what is private to the module that the quote is written in, and to the one that it is put in.
- [7.10.16] **Order.** The packages that a package depends on are finished first. Then all of its own macros run, those in what they gave after them, at most 64 deep, and only when none is left is anything else in it checked. So the macros of a package can use everything of the packages that it depends on, and in their own package what is written there: not what a macro declares, and not a declaration that has a call in its head or its fields. An impl that a macro gives, as `@derive` does, is one of the things that are not there for them.
- [7.10.17] When a macro has used a name, and another macro of the package then declares that name nearer to it, the declaration is an error, since the first macro meant something else by it.
- [7.10.10] **Errors.** `core::macros::fail(message)` ends a macro with an error at its call. A `Reader` and a `Text` have a `fail` that shows it at a token or a byte of what the macro was given (section 11.13). An error in the code that a macro gives is shown in what the caller wrote, when it is about that, and otherwise at the call, with a note of where the code is in the macro. It has no note when the macro is one of `core`. A trap in the macro itself is shown where it is, with a note of the call. A panic in code that a macro gave names the line of the call.
- [7.10.11] A macro is a function, so it can do what code can at compile time (section 7.6), and no more. It opens no files but with `@embed`, keeps nothing from one call to the next, and gives the same code for the same call.
- [7.10.18] **`unsafe` in a quote** covers all that is in its braces, what `$` puts in among it. So a macro puts an argument in outside of its `unsafe`, as `{ value := $x; unsafe { … } }`, when the caller should have to write `unsafe` for an argument that needs it.
- [7.10.19] **Seeing what macros give.** `hexc expand` prints each file of a package that calls macros, with what the calls gave in their place, and `hexc expand --only game::Health` one declaration, with what the calls above it added. What is printed is for reading. It may not compile, since a name in it no longer knows where it was written. A variable of a macro has a number after its name, as `value_1`, where another in the function looks the same.

## 8. Trait objects

[8.0.1] `any(Traits…)` is dynamic dispatch, mirroring `type(Traits…)` for static dispatch: `T: type(Draw)` is compiled once per type, while `&any(Draw)` calls through a vtable.

```
mut circle := Circle { r: 1.0 };
mut shapes: List(&mut any(Draw)) = List::new();
shapes.push(&mut circle);                       // &mut Circle coerces to &mut any(Draw)
for s in shapes.iter_mut() { s.draw(); }         // dynamic call

on_event := |e: &Event| log(e);
mut handlers: List(&any(fn(&Event): void)) = List::new();
handlers.push(&on_event);                       // closures of different types, one List
```

### 8.1 The any types

- [8.1.1] `any` is an unsized value of unknown type, used only behind `&any`, `&mut any`, `*any`, `*mut any`, and `*own any`. An owned trait object is a `*own any(…)`.
- [8.1.2] `any(T1, …, Tn)` is the same value plus the traits `T1` to `Tn`. Any trait may be listed. The bare `any` is `any()`.
- [8.1.3] **Canonical order:** the listed traits are deduplicated and sorted by full path, so `any(B, A)` and `any(A, B)` are one type.

### 8.2 Coercions

- [8.2.1] **To a trait object:** `&T` coerces to `&any(Traits…)` and `&mut T` to `&mut any(Traits…)` when `T` is a known type implementing every listed trait.
- [8.2.2] **Upcasting:** `&any(Traits…)` coerces to `&any(Others…)` when each of `Others` is one of `Traits` or a supertrait of one. This includes subsets (`any(A, B, C)` to `any(A, C)`), supertraits of a listed trait, and the bare `any`. Nothing is allocated. The new trait object may have a larger origin, behind a `&mut` too, since no other value can be put in its place.

### 8.3 Dynamic methods

A trait method is **dynamic**, and callable through a vtable, when:

1. [8.3.1] its first parameter is `&Self` or `&mut Self`;
2. [8.3.2] it has no `<…>` or comptime parameters of its own; and
3. [8.3.3] it names `Self` nowhere else in its signature, except as the owner of an associated type (`Self::Item`), which the trait object fixes, as `any(fn(A): R)` fixes `Call`'s `Output`.

- [8.3.4] Method lookup on a trait object finds the methods of every trait it lists and of their supertraits (section 9.8).
- [8.3.5] Calling a method that is not dynamic on a trait object, through `x.m()` or `Trait::m(x)`, is an error at the call, saying which condition fails.

### 8.4 When a trait object implements a trait

[8.4.1] `any(Traits…)` implements a trait `X` that it lists, or that one of its traits requires, only when every method of `X` and of the traits `X` requires is dynamic, and every associated constant among them is fixed by the trait object. Generic code given the trait object as a `T: type(X)` may call any of those methods, so only then may it be passed. The error at such a call names the method or constant that prevents it.

[8.4.2] For example, `Eq::eq` takes a second `&Self`, which a vtable cannot check is the same type, so no trait object implements `Eq` or `Ord`, and trait objects cannot be compared with `==`.

### 8.5 Generic code with trait objects

[8.5.1] A generic function instantiated with a trait object as a type argument, or a trait method named on one (`Draw::draw(o)`) or taken as a function value, calls the method through the object's vtable.

### 8.6 What a trait object hides

- [8.6.2] `x.cast(T)` with a compile-time `T: type(Reflect, 'static)` (7.2.7, 10.13.7) gives `?&T` from `&any(…)` and `?&mut T` from `&mut any(…)`: the reference when the concrete type is `T`, and `.none` otherwise. The trait object needs the origin `'static`, and `Reflect` among its traits or those that they require, as in `&any(Draw, Reflect, 'static)`. Without `Reflect`, code that made one from a plain `T` could ask it what `T` is.

[8.6.3] The layout of trait-object references and vtables is in section 12.4.

[8.6.4] `x.typeid()` on `&any(…)` or `&mut any(…)` gives the `TypeId` of the value’s concrete type (7.8.15). The trait object needs what `cast` needs.

### 8.7 Opaque result types

```
fn evens(xs: &[i32]): some(Iterator(Item = &i32)) {
    return xs.iter().filter(|x: &&i32| ((**x % 2) == 0));
}
```

- [8.7.1] **`some(Traits…)`** as a function’s result type, or inside it, stands for one concrete type that the body chooses and callers do not see. Callers know only that it implements the listed traits and their supertraits, with any associated constants fixed there (6.1.6). `evens` returns a filter over a slice iterator with a closure, a type that cannot be written.
- [8.7.2] **One type per instance.** Every `return` and the body’s final value must have the same concrete type, which becomes the result’s type; where they differ, the function returns an `any(…)` instead. In a generic function the concrete type may depend on the parameters and is decided for each instance.
- [8.7.3] **What callers see.** An opaque type implements exactly the listed traits and their supertraits. Nothing else leaks: `Copy`, `Send`, and `Sync` hold for callers only when listed or required by what is listed, so the signature stays the whole contract (10.1.6). Two calls of the same function instance give values of one opaque type; the opaque types of different functions are different types, even when their concrete types are the same.
- [8.7.4] **Origins.** `some(…, 'x)` may hold borrows with the origin `'x`, as `any(…, 'x)` may (10.13.6). An unwritten origin is filled by elision (10.8.5), as `'xs` is for `evens`. The hidden type also carries every borrow in the function’s type arguments, as a struct with those parameters would. So with `fn wrap<T: type(Debug)>(x: T): some(Debug) { return x; }`, the result of `wrap(&n)` borrows `n`, as a `List(&i32)` that holds `&n` does, whether or not the body keeps `x`.
- [8.7.5] **Where it may appear.** Only in the result type of a function with a body, trait methods included: there each impl chooses its own type, so the method is not dynamic (8.3). Not in parameters, which take generic parameters instead, nor in fields, constants, locals, or function types.
- [8.7.6] **Compile time and code generation.** `@typeinfo` of an opaque type gives a `some_type` that lists its traits only, and comptime code cannot see through it. Code generation uses the concrete type, so an opaque result costs nothing at run time.

## 9. Expressions and statements

[9.0.1] Everything except binding declarations and items is an expression, and every expression has a type. A block's value is its last expression without a `;`, and `void` (the value `{}`) when it has none.

### 9.1 Evaluation order

- [9.1.1] Subexpressions are evaluated left to right: operands, call arguments after the callee, fields and elements in the order written.
- [9.1.2] An assignment first evaluates the expressions inside its place, left to right: index values, and whatever gives a reference or pointer the place goes through. Then it evaluates the value. Then it finds the place, which runs index checks, `index_mut`, and `deref_mut`, and writes the value there (10.4.5). So `v[i] = v[j] + 1` borrows `v` mutably only once the value is computed, and works on a `List` as on an array.
- [9.1.3] A compound assignment `a op= b` goes in the same order, with `b` as the value, and reads the place only once it is found, so a change `b` makes to the place is seen: when `f()` sets `a[0]` to 100 and returns 1, `a[0] += f()` leaves 101. The place is found once, however it is written (10.4.6).
- [9.1.4] `and`, `or`, and `catch` evaluate their right side only when needed.
- [9.1.5] A call makes its borrows last, as an assignment finds its place last. For a `&p` or `&mut p` that is an argument, or that the receiver or the callee needs (9.8.3), the expressions inside `p` are evaluated in turn with the arguments, as 9.1.2 says. Once every argument has its value, the places are found and borrowed, from left to right. A reference passed on is reborrowed then too (10.11.9). So `v.push(v.len())` and `rows[0].push(rows.len())` work, and a change that an argument makes to a place is seen.

### 9.2 Bindings and statements

- [9.2.1] `p := e;` declares the bindings of the pattern `p`, with types inferred from `e`; `p: T = e;` declares them with the type `T`, and `p: T;` declares them with no value. A leading `mut` makes every binding in the pattern mutable, as in `mut x := 0;` and `mut .{ a, b } := pair;`; `mut` on one binding inside the pattern makes only that one mutable, as in `.{ mut a, b } := pair;`; and both at once are an error. An immutable binding declared without a value must be assigned exactly once, and a mutable one at least once, before it is read; a mutable one may also be assigned field by field (9.2.7). `x = e` assigns an existing binding and never declares one.
- [9.2.2] **Definite assignment.** A binding is assigned at a point when every path from its declaration to that point assigns it. A path ends where an expression of type `never` runs, so a branch that returns, breaks or continues does not count against a later read. A `while` or `for` body may run zero times, so its assignments count only inside it; a `loop` is left only by `break`, so what is assigned before every `break` of it is assigned after it. Reading a binding that is not assigned is an error at the read, and assigning an immutable binding that may already be assigned is an error at the assignment.
- [9.2.3] A declaration’s pattern must be irrefutable unless the declaration has an `else` (9.2.6). The binding conditions `if p := e` and `while p := e`, and their `mut` forms, accept refutable patterns.
- [9.2.4] A place is writable when it is a `mut` binding, or a path through `&mut` or `*mut`. A path through a `*own` is writable when the `*own` itself is. `mut` marks bindings, and appears otherwise only in `&mut T`, `*mut T`, `&mut x`, and the types `type(mut fn(…))` and `any(mut fn(…))`. Mutability belongs to the place: a value moved out of a `mut` binding into an immutable one is immutable there.
- [9.2.5] An item declared in a block is local to that block.
- [9.2.6] `p := e else { … };` runs the block when the value of `e` does not match `p`, so `p` may be refutable; `p: T = e else { … };` and the `mut` forms take an `else` the same way. The block must have type `never`: it leaves by `return`, `break`, `continue`, or a trap, and a block that can finish is an error. The bindings of `p` are not in scope in the block, and are after the statement. `e` cannot end in `}`, so `v! := if c { a } else { b } else { return; };` is an error, and the `if` goes in parentheses. For an optional or a result, `v := e catch return …;` says the same more briefly (9.13.3).
- [9.2.7] **Assignment field by field.** A `mut` binding declared without a value may be assigned one field at a time, as in `mut p: Point; p.x = 1; p.y = 2;`, and so may a struct inside it, as in `p.inner.s = 3;`. Each field then counts as a binding of its own for definite assignment (9.2.2): a field may be read once it is assigned, and the whole value, or a struct inside it, may be read, moved, or borrowed only once every field below it is assigned. In an instance of a generic function, `@field(obj, f.name) = v` in a `comptime for` assigns that field the same way, so a field the loop leaves out on some path is an error at the read. A union, tagged or raw, is always assigned as a whole value, so `u.f = v` is never its first assignment, and an immutable binding declared without a value is assigned once, whole.

### 9.3 Arithmetic

- [9.3.1] **No implicit numeric conversions.** Both operands of an arithmetic operator on primitives have the same type; `as` is the only conversion.
- [9.3.2] **Literals** must fit their type, which is the one a suffix names (2.3.8) or else the inferred one. A `-` written directly before an integer or float literal makes one negative literal, whose value is checked whole, so `-9223372036854775808` is an `i64`. A negative literal must not have an unsigned type; `-0` is 0, not negative. A float literal fits when it rounds to a finite value of its type: `1e40` does not fit an `f32`, while `1e-50` rounds to zero and does.
- [9.3.3] **Integer arithmetic is checked.** `+`, `-`, `*` and unary `-` trap with code 1 on overflow, and so does `/` for `MIN / -1`. The wrapping, saturating, fallible, and unchecked forms are in section 13.2.
- [9.3.4] **Division** truncates toward zero, and `%` takes the sign of the dividend. `MIN % -1` is 0 and does not trap. Integer division or remainder by zero traps with code 2.
- [9.3.5] **Shifts:** the amount may be any integer type, and the result has the left operand's type. A negative amount, or one at or above the left type's bit width, traps with code 1. `>>` is arithmetic on signed types and logical on unsigned ones.
- [9.3.6] **Floats** follow IEEE 754: no float operation traps.
- [9.3.7] **Bitwise operators** bind tighter than comparisons, so `x & MASK == 0` is `(x & MASK) == 0`.
- [9.3.8] **User types** get operators through the operator traits (section 6.4): `a + b` uses the `Add` impl of `a`'s type whose `Rhs` fits `b`, and has that impl's `Output` as its type. `a += b` is `a = (a + b)` (10.4.6), so a type that implements `Add` has `+=` as well.

### 9.4 Comparison and logic

- [9.4.1] `a == b` is `Eq::eq(&a, &b)` and `a != b` its negation; `a < b` and the other orderings call `Ord::cmp(&a, &b)`, except on floats and on arrays, slices, and anonymous structs and unions, which compare as section 6.5 describes. Comparing never moves or copies an operand.
- [9.4.2] `A == B` and `A != B` on two types are true when both are the same type, with every argument filled in: `List(i32) == List(i32)` holds, and `i64 == i32` does not. Bounds play no part. Types are values only at compile time (section 7), so this works in code that runs at compile time, such as `comptime if T != void { … }`, and is an error elsewhere. Types have no order.
- [9.4.3] `and`, `or` and `not` take `bool` operands.

### 9.5 Casts

[9.5.1] `x as T` is the only conversion syntax, and it never traps.

| From | To | Result |
| --- | --- | --- |
| [9.5.2] integer | integer | Narrowing keeps the low bits; widening sign- or zero-extends by the source's signedness. |
| [9.5.3] integer | float | The nearest float. |
| [9.5.4] float | integer | Saturates at the target's range; NaN gives 0. |
| [9.5.5] float | float | IEEE conversion. |
| [9.5.6] `bool` | integer | `false` is 0, `true` is 1. |
| [9.5.7] `char` | integer | The code point, wrapped to the target width. |
| [9.5.8] `u8` | `char` | The byte as a code point. |
| [9.5.9] named all-void union | integer | The tag’s value, wrapped to the target width. |
| [9.5.10] `&T`, `&mut T` | `*T` | The address, with the same pointee type; `&mut T` may also become `*mut T`. Safe: only dereferencing needs `unsafe` (10.21.5). |
| [9.5.11] `*T`, `*mut T` | `*U`, `*mut U` | The same address and provenance. Safe, like every pointer cast (10.21.6): a write through the result still needs `unsafe`, and memory that may be written. |
| [9.5.13] `*T`, `*mut T` | usize | The address, for a T that is sized or a foreign type (10.22.9). Safe, and exposes the pointer’s provenance (10.21.9). |
| [9.5.14] integer | open union (5.3.8) | The union with that tag value, converted to the tag type first as 9.5.2 says. |

[9.5.12] `x as T` where `x` already has type `T` is allowed and does nothing. Integer to `char`, integer to any union that is not open, anonymous union to integer, and integer to raw pointer are not allowed. `ptr_from_addr` makes a pointer from an address (7.7.29). In generic code, `core::num::cast` converts one integer type to another (11.8.13).

### 9.6 Coercions

[9.6.1] A coercion converts a value implicitly where the expected type is known: a declaration with a type, an assignment, a call argument, a returned value or a block's last value, a field in a struct or union literal, an array element, a `break` value, the branches of `if` and `match`, and the right side of `catch`, which coerces to the success type. At most one coercion applies at each place.

[9.6.10] **With no expected type,** the first branch of an `if` or `match`, element of an array literal, or `break` value of a loop whose type is not `never` sets the type, which is then expected of the later ones: `[Point { x: 1, y: 2 }, .{ x: 3, y: 4 }]` holds two `Point`s, `if c { 1 } else { .none }` is an error, and `x: ?i32 = if c { 1 } else { .none };` is not.

[9.6.11] **A value whose type is not known yet** becomes the expected type, with no coercion. A number literal is known to be a number, so it still becomes the success value of a `?T`.

- [9.6.2] `never` to any type.
- [9.6.3] A declared function, or a closure with no captures, to a function type of the same signature (10.14.9), or to a `?T` or a `T!E` whose success value has such a type.
- [9.6.4] **Success.** `T` to `?T`, and `T` to `T!E`: the value becomes the success value, one level deep. An error and `.none` are always written out, as `.{ err: e }` or `err(e)`, so nothing is ambiguous when `T` and `E` are the same type.
- [9.6.5] `&mut T` to `&T`, `&T` to `*T` or `?*T`, `&mut T` to `*mut T`, `*T`, `?*mut T`, or `?*T`, `*mut T` to `*T` or `?*T`, and `?*mut T` to `?*T` (10.21.5). A `&mut` that becomes a raw pointer is not moved, since only its address is taken. Where `T` is sized or a foreign type, the pointer that results may point to `void` instead, so that `&x` becomes a `?*void`, and a raw pointer coerces to the same pointer to `void`, as `?*T` does to `?*void`.
- [9.6.6] Behind a reference, shared or not, the pointee may change: `[T; N]` to `[T]`, a known type to `any(Traits…)`, and an upcast between trait objects (section 8.2). `&mut [T; N]` to `&[T]` changes both at once and is still one coercion. The pointee of a `*own` changes in the same ways, so `*own Circle` coerces to `*own any(Draw)`.
- [9.6.7] **Deref.** `&T` coerces to `&T::Target` when `T` implements `Deref`, and `&mut T` to `&mut T::Target` when it implements `DerefMut` (section 6.4): `&List(T)` to `&[T]`, and `&String` to `&str`, shared only, since `String` has no `DerefMut`. It is a call of `deref` or `deref_mut`, tried only when the two pointees do not unify, and it goes on to the target’s own target as 9.7.10 says, so `&Rc(List(T))` coerces to `&[T]`. However many steps it takes, it is one coercion. `&mut T` also coerces to `&T::Target` through `deref`, as one coercion, so `&mut v` on a `List(T)` is accepted where `&[T]` is expected.
- [9.6.9] **Anonymous unions widen.** A value of an anonymous union type coerces to another anonymous union type that has every one of its variants, each with the same name and the same payload type. The target may list more variants, in any order; the conversion moves the payload and sets the target’s tag for its variant. A variant with the same name and a different payload type makes the coercion an error that names the variant. Payloads are compared whole: a payload that is itself a union does not widen, and nothing is flattened. Named unions never widen, and widening applies only where both types are known, never through a type parameter (7.2.1).
- [9.6.12] **Pattern types** (5.10). A value of a pattern type on `T` to `T`, or to another pattern type on `T` that has all of its values, where both sets are known. Behind a pointer, `&P` and `&mut P` to `&T`, and `*P` and `*mut P` to `*T`, but never to a `&mut T` or a `*mut T`, through which another value could be written.

[9.6.8] Anything else must be the same type, so the two types are unified.

### 9.7 Places, fields and indexing

- [9.7.1] **Places** are locals, fields `x.f`, tuple fields `x.0`, elements `a[i]`, dereferences `*r`, and `@field(x, f)`.
- [9.7.2] **Field access** looks through any number of references and `*own` pointers, and then through `Deref` (9.7.10): `b.x` on a `*own Point` is a field of the `Point`.
- [9.7.3] **A tagged union’s field** `u.f`, read by value, is a match on that variant: it gives the payload as a `?T`, copied or moved. `&u.f` borrows the payload in place and is a `?&T`, and `&mut u.f` a `?&mut T`. A method call `u.f?.m()` borrows it in place as well (9.10.4, 9.10.5). Each is `.none` when another variant is active, and none of them traps (10.17.4). `u.f = v` is an error, since it would not say whether the variant changes: `u = .{ f: v }` changes it, and `if p! := &mut u.f { *p = v; }` writes the payload of the active one.
- [9.7.4] **Indexing** `a[i]` works on arrays and slices, and on types implementing `Index` (section 6.4). A type with no `Index` of its own is indexed through its `Deref` target, as `List(T)` is through `[T]`, following targets up to 16 times; the place is `*Deref::deref(&a)`, or `*DerefMut::deref_mut(&mut a)` where it is written or borrowed `&mut`. The index of an array or slice is of any integer type, and its value is the index: one that is negative, or at or past the length, traps with code 3. An index whose type nothing else fixes, such as a literal, is a `usize`. The same holds for the bounds of a slice (9.7.6).
- [9.7.5] **Indexing other types** goes through `Index` and `IndexMut`, and `a[i]` is always a place. It is `*Index::index(&a, i)`; where the place is assigned to, compound-assigned, borrowed `&mut` or passed as a `&mut` receiver, it is `*IndexMut::index_mut(&mut a, i)` instead, and `a` must be a mutable place. Reading it copies, and a value that is not `Copy` is taken out with `take` or `replace` (10.4.2). A type with exactly one `Index` impl gives the index its expected type, so `grid[.{ x: 1, y: 2 }]` needs no annotation. The impl's index type may be anything, including a reference, as in `m[&key]`.
- [9.7.6] **Slicing** `&a[lo..hi]` gives a `&[T]` (or `&mut [T]`), and `&s[lo..hi]` on a `str` gives a `&str`. The bounds are of one integer type, as in any range. Omitted ones are 0 and the length. `&a[lo..=hi]` includes `hi`, and `&a[lo..+n]` and `&a[lo..+=n]` are `&a[lo..lo+n]` and `&a[lo..=lo+n]`. A bound out of range, or `lo > hi`, traps with code 3; a `str` bound off a character boundary traps with code 4.
- [9.7.7] **Counted ranges** `a..+n` and `a..+=n` are `a..(a + n)` and `a..=(a + n)`, except that `a` is evaluated once. The sum is typed and computed as `a + n` is, so it traps on overflow, and its type must be `a`'s. `a` is used twice, so its type must be `Copy`. `..+n` has no start and is an error (write `..n`), and counted ranges are not patterns.
- [9.7.8] **Array concatenation:** `a ++ b` joins `[T; N]` and `[T; M]` into `[T; N + M]`, moving both operands. It applies only to arrays. There is no `++=`.

[9.7.9] **Tuple slicing.** On a tuple `t`, `t[r]` where `r` is a range with compile-time bounds is a new tuple of those elements, in order. `t` is evaluated once, and each element is read as `t.i` reads it: a `Copy` element is copied, any other moved, which is an error through a reference. A bound out of range, or a start past the end, is a compile error. When the type of `t` is a type parameter, the type of `t[r]` is known only where that parameter is filled in (7.2.5): it may be written there or be spread (9.8.5), and anywhere else is an error.

[9.7.10] **Looking through `Deref`.** A type that implements `Deref` stands for its target. When a field access, a method call (9.8.2), an index (9.7.4), or the coercion of a reference (9.6.7) does not fit a type, it is tried on the type’s `Deref` target, then on that type’s target, and so on, up to 16 times, and the first that fits is taken. A field or function that is not visible where it is named does not fit. `*x`, for an `x` that is not a reference, a raw pointer, or a `*own`, is its target, one step on. The place reached is `*Deref::deref(&x)`, or `*DerefMut::deref_mut(&mut x)` where it is written or borrowed `&mut`, so a value that is not `Copy` cannot be moved out of it. Looking through only ever turns one reference into another. Nothing in the source shows these calls, so a type whose value takes work to produce should offer a named function instead.

### 9.8 Calls and method lookup

- [9.8.1] **Calls.** `f(args)` calls a function item, or a value whose type implements `Call`, `CallMut`, or `CallOnce`, through the first of these it has, as `Call::call(&f, .{ args })`. The callee is looked for through any number of references, so an `h: &any(fn(&Event))` is called as `h(e)`. A function-typed field is called as `(x.f)(args)`.
- [9.8.2] **Uniform method calls.** `x.f(args)` calls a function `f` of an impl or a trait with `x` as its first argument, exactly as `T::f(x, args)` does. A free function is never found this way, and is called only as `f(x, args)`. The receiver `x` is for the first parameter `f` declares, which is passed at run time: a function whose first parameter is a comptime one cannot be called this way. Lookup tries, in order: functions in impls of `x`'s type; then traits in scope (4.4.10) that the type implements (for a trait object, the traits it lists and their supertraits). The first tier with a match wins, and two matches in one tier is an error. A function that is not visible where the call is written is no match; when nothing else matches, the error says that it is private, or suggests `f(x, args)` when a free function `f` in scope accepts `x`. For a pattern type, the type that it is on is tried next (5.10.10). When no tier matches and the type implements `Deref`, lookup starts again on its target, up to 16 times, and the receiver becomes the place `*Deref::deref(&x)`, or `*DerefMut::deref_mut(&mut x)` for a method taking `&mut`: `v.len()` finds `List`'s own `len`, and a function taking `&[T]` is called on a `List(T)` through its slice. `core` implements `Deref` and `DerefMut` for `[T; N]`, with `[T]` as the target, so an array has every method of a slice, and `a.len()` on a `[T; N]` is `N`. Lookup does not look through `Deref` inside `x?.f()`.
- [9.8.3] **Auto-reference.** The receiver is referenced or dereferenced as many times as the first parameter needs: `x.len()` works on a local, and `s.draw()` works on an `&&mut any(Draw)`. References are looked through to find the type.
- [9.8.4] **Explicit inference arguments:** `f<A, B>(args)`, `x.method<A>(args)`, and, as a value, `f<A, B>` (3.5.3). The list gives exactly the `<…>` parameters of `f` or of the method (7.1.1). A function with comptime parameters is never a value, since only a call supplies their arguments: `parse<Test>` alone is an error, while `(parse<Test>)(&[1])` is a call.

[9.8.5] **Spread.** In an argument list, `...t` on a tuple `t` stands for `t.0, …, t.(n-1)` in order, and `t` is evaluated once, where it is written: `f(a, ...t)` is `f(a, t.0, t.1)` for a two-element `t`. Each element is read as `t.i` reads it, as in 9.7.9. An element of a spread cannot be a comptime argument, and a builtin’s arguments take no spread. A call that spreads a tuple whose type is a type parameter is checked with that parameter filled in (7.2.5), and takes its type from context as a `comptime if` does (7.5.3): `n: i32 = add(...t)`.

### 9.9 Literals and construction

```
Vec2 { x: 1.0, y }                 // named struct literal; `y` is shorthand for `y: y`
p: Vec2 = .{ x: 1.0, y: 2.0 };     // type from context
c: Color = .red;                   // void variant from context
s: State = .{ running: r };        // union: exactly one field
t := .{ 1, true };                 // tuple
[1, 2, 3]                          // array
[0 ** 16]                          // array of 16 zeros
b: [u8; 2] = .{ 1, 2 };            // array from context
Config { size: 4, ... }            // the other fields from Default
Config { size: 4, ...old }         // the other fields from `old`
```

- [9.9.1] A struct literal names every field exactly once, unless `...` gives the others (9.9.6). A union literal names exactly one field.
- [9.9.2] **A `void` variant** is written `.idle`, or `State::idle` with its type. A shorthand field always reads the variable of the same name, in a union’s literal as in a struct’s, so `.{ idle }` is `.{ idle: idle }`.
- [9.9.3] `.{ a, b }` is a tuple unless the expected type is a struct or union with named fields; then `a` and `b` are shorthand fields. With no type expected where it is written, a literal's values make its type, an anonymous struct with its fields in the order they are written: `t := .{ 1, true };` is a `struct { i32, bool }`, `p := .{ x: 1, y: 2 };` is a `struct { x: i32, y: i32 }`, and `.{}` is a `struct {}`. Nothing later changes that, though a number in it still takes its type from inference (7.2.4), so `p` never becomes a `Point`: `p: Point = .{ x: 1, y: 2 };` makes one. In a literal with names, a value that is a name alone is a shorthand field, and any other value without a name is an error. Where a `?T` or `T!E` is expected, `.{ ... }` alone is the default of the union itself (9.9.6), and a literal or a `.name` that names one of the union's variants, as `.{ err: e }` and `.none` do, fills the union. Any other fills `T` and then becomes the success value, so `p: ?Point = .{ x: 1, y: 2 };` works.

[9.9.4] In a literal with positional fields, a tuple’s or a struct’s, `...t` stands for the elements of the tuple `t` as in 9.8.5: `.{ a, ...t, b }`. In a literal of a struct with named fields, `...` gives the fields not named instead (9.9.6).

[9.9.5] **Arrays.** `[a, b, c]` lists the elements. `[e ** N]` repeats one: `e` is evaluated once, its type must be `Copy`, and `N` is a compile-time `usize`. Each side of the `**` is a whole expression. `[T]` and `[T; N]` are always types. Where an array is expected, `.{ a, b, c }` lists its elements too, exactly one for each, and `&.{ a, b, c }` gives a reference to an array or a slice where one is expected, as in `register(&.{ i32 })`. `...t` spreads a tuple among them (9.9.4).

[9.9.6] **The rest of a struct.** In a struct literal, a last `...` takes every field not named from the type’s `Default::default()`, and a last `...e` takes them from `e`, a value of the same type. `Config { size: 4, ...e }` means `{ mut t := e; t.size = 4; t }`, with the named fields’ values evaluated before `e`. So `e` is moved whole, the values replaced are dropped, and the fields taken from it need not be visible. `.{ ... }` with nothing else is `T::default()` for whatever type `T` is expected, a union or a generic parameter bounded by `Default` included. A `...` or `...e` in a literal with names, and `.{ ... }`, need an expected type, or one written before the `{`.

### 9.10 Optionals and results

- [9.10.1] **Taking the value** always says what happens when there is none. `x catch @panic("why")` traps with that message, and any other `catch` gives another value or leaves. A pattern uses the value where it is, without moving it: `p! := &mut x else { return; };` makes `p` a reference to the success value of `x`.
- [9.10.2] **`x catch other`** is the success value, or `other` when there is none (9.13.3).
- [9.10.3] **`opt?.field`** and **`opt?.method()`** on a `?T` give `.none` for `.none`, and otherwise the result, as the success value of an optional.

The value inside an optional is borrowed in place (10.17.3). In `opt?.method()`:

- [9.10.4] **A method that borrows its receiver `&`** is called on a shared borrow of the value inside the optional.
- [9.10.5] **A method that borrows it `&mut`** is called on a mutable borrow of the value inside the optional, so `o?.push(x)` changes the value in `o`. `opt` must be a mutable place. The arguments are evaluated after the test and before that borrow (9.1.5). Until it is made, `opt` is shared-borrowed as what a `match` tests is (10.11.12), so they may read `opt` but not write it. A reference the method returns borrows `opt`.
- [9.10.6] **A method that takes its receiver by value** moves the value out of the optional, which is an error through a reference.

[9.10.7] `opt?.field` reads the field as any union payload is read: a `Copy` field is copied, and any other field moves the optional, which is an error through a reference. `&opt?.field` borrows the field in place and is a `?&F`, and `&mut opt?.field` a `?&mut F`.

### 9.11 Control flow

- [9.11.1] **`if`** takes a condition (9.11.10). Without `else` it has type `void`. With `else`, the branches must agree after coercion.
- [9.11.2] **`match`** tests arms in order and runs the first whose pattern matches and whose guard (`pattern if cond`) is true. It must be exhaustive; a missing case is an error that names it. An arm with a guard never counts toward exhaustiveness. A `match` on an open union (5.3.8) needs an arm that takes the values not listed, a `_` or a binding, even when it names every variant. Integer and `char` ranges are checked exactly, so a `u8` matched by `0..=127` and `128..=255` needs no `_`, and a `char` match needs no arm for the surrogates U+D800 to U+DFFF.
- [9.11.3] **`while cond { … }`** loops while its condition (9.11.10) holds. It has type `void`, and `break` in it, as in `for`, takes no value.
- [9.11.4] **`loop { … }`** repeats until `break`; `break value` gives the loop's value.
- [9.11.5] **`for p in e { … }`** runs its body once for each item of the iterator `e`, whose type must implement `Iterator`. `e` is copied or moved into the loop, and temporaries in it live until the loop ends (10.2.6). The loop is this, where `it` is a name the program cannot see:

  ```
  {
      mut it := e;
      loop {
          p := Iterator::next(&mut it) catch break;
          body
      }
  }
  ```

  The pattern `p` must be irrefutable, and its type is the iterator's `Item`. `break` and `continue` in the body, labelled or not, refer to this loop; `continue` goes on with the next item. A `for` loop has type `void`. A range is an iterator, as in `for i in 0..n`. A container gives one through a method: `xs.iter()` borrows its items, `xs.iter_mut()` borrows them mutably, and `xs.into_iter()` moves them out. When `e`'s type does not implement `Iterator` but has these methods, the error suggests them. `&mut I` is an iterator when `I` is, so `for x in &mut it` goes on with an iterator where it stands and leaves the rest of the items for later.
- [9.11.6] **Labels:** `name:` before `while`, `for` or `loop`; `break :name value` and `continue :name` target it. Only loops take labels. Only the body of a loop is inside it: a `break` or `continue` in its condition or its iterable refers to a loop around it. Of nested loops with one label, the innermost is the target.
- [9.11.7] **`return e`**, **`break`** and **`continue`** have type `never`.
- [9.11.8] **`defer`** and **`errdefer`** register code that runs when the enclosing block is left; section 10.7 defines when they run, in what order, how they interact with moves and borrows, and what they may contain. `defer e;` drops `e`'s value, as an expression statement does, and the block of `defer { … }` must give `void`. A trap ends the program without running pending deferred statements (section 10.23).
- [9.11.9] `return` and `try` leave the function they are in. Where there is no function to leave, in a constant's value or in a `comptime` expression, which is computed on its own (section 7.5), each is an error. Likewise, `break` and `continue` cannot leave a closure or a `comptime` expression for a loop around it.
- [9.11.10] **Conditions.** A condition is one or more parts separated by commas, each a `bool` expression or a binding `p := e`, written `mut p := e` for mutable bindings: `if a! := o, b := (a + 1), c! := find(b), c > 2 { … }`. The parts are evaluated in order, up to the first that is `false` or does not match. The condition holds when every part does. A binding is in scope in the parts after it and in the body, but not in the `else`.
- [9.11.11] **A binding that cannot fail** is allowed in a condition. When it is the whole condition, as in `if x := opt`, the body always runs, and the compiler warns, suggesting `x!` when the value is an optional or a result. A warning is a message that changes nothing about the program and does not stop it from being built.
- [9.11.12] **As a statement,** an `if` or `match` with no `;` after it must have type `void`. A `;` drops its value.
- [9.11.13] **An arm that never runs.** The compiler warns of an arm of a `match` when the arms before it that have no guard already match everything it does, as the `5` in `match n { other => …, 5 => … }`. It says nothing of code that is checked with parameters filled in (7.2.5), where other arguments may need the arm.

### 9.12 Patterns

| Pattern | Matches |
| --- | --- |
| [9.12.1] `_` | anything; binds nothing |
| [9.12.2] `x`, `mut x` | anything, binding it immutably or mutably |
| [9.12.3] `42`, `-1`, `'a'`, `"s"`, `true` | a literal |
| [9.12.4] `0..10`, `'a'..='z'`, `10..`, `..0`, `..=9` | a range of literals or constants, up to the last value or from the first where an end is left out |
| [9.12.5] `Vec2 { x, y: 0.0 }`, `.{ x, .. }` | a struct, named or inferred; `..` ignores the other fields |
| [9.12.6] `State { running: r }`, `.{ running: r }` | one union variant, matching its payload, with no `..` |
| [9.12.7] `.idle`, `State::idle`, `LIMIT` | one union variant by its tag alone, whatever its payload, or a constant |
| [9.12.8] `.{ a, b }` | a tuple, by position |
| [9.12.9] `p!` | a `?T` or `T!E` whose success value matches `p` |
| [9.12.10] `a \| b` | either alternative; each binds the same names, with the same types |
| [9.12.13] `[a, b, c]` | an array or slice of exactly that length, element by element |
| [9.12.14] `[first, ..]`, `[.., last]`, `[a, ..rest, z]` | an array or slice with at least the listed elements; ..rest binds the ones between |

- [9.12.11] Field shorthand `{ x }` binds the field to `x`, `{ mut x }` binds it mutably, and `{ x: p }` matches it against `p`. The shorthand `{ x }` is an error where `x` names something known at compile time (4.4.5), since it would compare the field instead of binding it: `{ x: x }` compares, and `{ x: y }` binds. In a union pattern the shorthand binds the payload, a `void` one included; `.x` tests the tag and binds nothing.
- [9.12.12] **Binding modes:** matching through a reference binds every part by reference: the fields of structs and tuples, the elements of arrays and slices, and the payloads of unions (10.17.3). The references are shared if any reference on the way to the part is. A `mut` on a binding there is an error, since the binding is a reference and not the part. Matching a value binds `Copy` parts by copy and other parts by move.
- [9.12.18] **When a binding gets its value.** Once its arm is chosen. In the guard, the name of a binding stands for the part it matches, which is shared-borrowed (10.11.12), so a guard may read it but neither move nor change it.
- [9.12.19] **A constant** in a pattern stands for the pattern that would be written for its value. The value is computed while the program is compiled, so matching runs no code for it, and constants count toward covering every case as written patterns do. The value must be one whose pattern could be written there: a number, `bool`, `char`, or `str`, or a struct, tuple, array, or union of such values whose fields are visible.
- [9.12.20] **A type** in a pattern, by its name or a path, matches that type where types are matched, as in `comptime match T { u8 => …, Player => …, _ => … }` (7.5.6). Anywhere else it is an error, so the name of a type is never a new name by mistake. A match of types always needs an arm that takes any other. A type that is written in another way, such as `?i32` or `List(u8)`, is compared in a guard: `t if t == ?i32`. The name of a parameter that is a value is an error, since no pattern can be written for a value that is not known; a guard compares it too: `x if x == N`.
- [9.12.15] **Array and slice patterns.** A pattern has at most one `..`. On an array `[T; N]`, a pattern without `..` lists exactly `N` elements and one with `..` at most `N`; both are irrefutable, and `..rest` binds a `[T; M]`, where `M` is `N` minus the elements listed. On a slice, which is matched through a reference, the pattern checks the length, so it is refutable, and `..rest` binds a slice behind the same kind of reference. Matched by value, an array pattern moves out the elements it binds (10.4.2); through a reference it binds references (9.12.12). The listed positions and the rest are disjoint places (10.11.5).
- [9.12.16] **`comptime` patterns.** The arm `comptime t => e` is written out once for each value of the matched type, with `t` a compile-time value in each copy; for an open union (5.3.8), once for each variant listed. The type must be `bool` or an all-void union; any other is an error, which for an integer suggests matching the values needed, and for a union with payloads the next form. The arm `.{ comptime t: p } => e` is written out once for each variant of a union, with `t` that variant’s tag (7.7.13), and matches its payload against `p`:

  ```
  match s {
      .empty => out.write("nothing"),
      .{ comptime t: x } => {
          out.write(@tagname(t));
          out.write(x);
      }
  }
  ```

  For a `union { circle: f32, rect: Rect, empty }` this is `.{ circle: x } => …` and `.{ rect: x } => …`, with `t` replaced. A value or variant that the arms before it already match in full gets no copy. Each copy is checked on its own, and the copies count toward the limit of 12.5.8. On a value whose type is a type parameter, they are written out where that parameter is filled in (7.2.5). The variants of an optional are known without knowing what it holds.
- [9.12.17] A `comptime` pattern is the whole pattern of an arm of a run-time `match`: it is not inside another pattern, not an alternative of `|`, and not in a condition or a declaration. A guard applies to every copy.

### 9.13 Errors: try and catch

[9.13.1] Errors are ordinary values: a function that can fail returns a `T!E`, whose `E` is usually a union, or a `?T` when there is nothing to say about the failure. `try` and `catch` work on these two types alone.

```
fn load(path: &str): Config!union { io: IoError, parse: ParseError } {
    text := try read(path);               // on failure, returns the error from `load`
    if text.is_empty() { return .{ err: .{ parse: .empty } }; }
    return try parse(&text);              // the success value of `load`
}

config := load(path) catch |e| fallback(e);
port := find_port(&config) catch 8080;
```

- [9.13.2] **`try e`** is the success value of `e`, or returns the failure from the function. On a `T!E` the function must return a `U!F`, and the error `x` is returned as `.{ err: x }`, where it coerces to `F` as any returned value does (section 9.6). So an anonymous union of errors widens to one that lists more (9.6.9), and any other conversion is written out, as in `load(path) catch |e| return .{ err: AppError::from_load(e) }`. On a `?T` the function must return an optional, and `.none` is returned.
- [9.13.3] **`e catch other`** is the success value of `e`, or `other` when there is none. `other` is evaluated only then, and has the success type, with coercion, or `never`: `catch return .none` and `catch break` leave instead. `catch |x| other` binds the error of a `T!E` to `x`; on a `?T` there is nothing to bind, and a binding is an error. To try a second optional before a default, group from the right: `a catch (b catch 0)`.
- [9.13.4] There is no conversion between a `?T` and a `T!E`: `m.get(&k) catch return .{ err: .missing }` says which error a missing value is.
- [9.13.5] There is no postfix `?`; propagation is always written out.

### 9.14 Closures

```
f := |x: f32| x * scale;              // borrows scale
g := |a: i32, b: i32|: i32 { a + b };
```

- [9.14.1] A closure captures each place path it names in the weakest mode its body needs, and `move |…|` makes every capture a move (10.14.1).
- [9.14.2] A closure that borrows a local cannot outlive it: returning or storing one past the local’s scope is a borrow error, fixed with move (10.14.3).
- [9.14.3] Each closure has its own anonymous type, implementing the call traits its body allows (10.14.4). Whether it is `Copy` follows from its captures (10.14.5). One with no captures coerces to `fn(A): R`. A parameter with no written or expected type takes the type the closure's uses give it, or else one inferred from its body (deferred checking, section 7.2). A closure passed for a generic parameter takes its parameter and result types from that parameter's `Call` bound, once the call's receiver and earlier arguments are known, so `it.map(|x| x * 2)` needs no annotation.
- [9.14.4] Parameters are patterns with optional types. A return type requires a block body.

## 10. Memory model

[10.0.1] Hexlang manages memory through ownership, moves, and statically checked borrows. There is no garbage collector, and no reference needs a check at run time.

### 10.1 Scope and guarantees

[10.1.1] **Scope.** This chapter defines ownership, copying and moving, dropping, `defer` and `errdefer`, references and origins, the borrow checker, unions, static data, interior mutability, allocation, unsafe code and the abstract machine, foreign functions, traps, threads, and how all of it runs at compile time.

[10.1.2] **The safety guarantee.** A program whose code contains no `unsafe` block, and which calls only sound libraries, has no undefined behaviour. In particular it has no use after free, no double free, no dangling reference, no data race, no read of uninitialized memory, and no invalid value. Leaking memory or a resource is possible and is not undefined behaviour (10.6.1).

[10.1.8] **The ten rules.** The guarantee rests on these. Every other rule about safety in this document follows from them, and one that does not is a mistake in it.

1. **One owner.** Every value has one owner. Using a value moves it, unless its type is `Copy` (10.3.1, 10.4.1).
2. **A read finds a value.** A place is read only when it is there and holds a valid value of its type (10.2.4, 10.21.10). What can only be told while the program runs, such as whether an index is in bounds, is tested then, and a failed test traps.
3. **Loans.** A borrow is a loan on a place. While a `&` is in use, nobody writes that place. While a `&mut` is in use, nobody else touches it (10.11.6).
4. **A value carries its loans.** Every loan that went into a value is in it, wherever it goes (10.11.3).
5. **A drop uses them.** Dropping a value counts as using every loan in it, but for those in a plain parameter, which nothing can look at (10.16.3).
6. **Signatures.** A function is known only by its signature. Its body and its callers are both checked against that (10.1.6).
7. **Bounds.** Generic code knows only what its bounds say, and every bound is checked at every use (7.2.1, 10.9.6). A type implements a trait in one way at most (6.2.4).
8. **Compile time first.** Compile-time code runs first, and what it leaves is checked like any other code. It carries the origins of types, and never sees one (10.15.1).
9. **Threads.** What another thread can reach is `Send` or `Sync` (10.24.1).
10. **`unsafe`.** Only `unsafe` can do what these rules cannot check (10.21.2).

[10.1.9] **Nothing else needs a rule.** The rest of the language says what simpler code it stands for, and that code is checked. A closure is a struct of its captures and a function (10.14.8), an optional is a union (10.17.2), a pattern is tests and reads of parts, a `for` is a loop that calls `next` (9.11.5), and a deferred statement is written out at each exit (10.7.9). So a new feature is safe when what it stands for is, and one that needs a safety rule of its own has to change these ten first.

[10.1.4] **Unsafe code.** Code inside `unsafe` may break the guarantee only by violating a rule of section 10.21. Upholding those rules is the responsibility of whoever writes the `unsafe` block.

[10.1.5] **One meaning everywhere.** A program means the same thing compiled for any target and evaluated by the compile-time interpreter. No build mode changes what a program means: checked arithmetic is checked in every build, and no check is removed except where it provably cannot fail. A shader (section 14.9) differs in three things that are said there: a trap ends one thread rather than the program (14.9.23), the last digits of floats may differ (14.9.25), and one that is made `unsafe` without checks has none in a release build (14.9.24).

[10.1.6] **Signatures are contracts.** Every check in this chapter runs on one function at a time and relies on other functions only through their signatures. Whether a program compiles never depends on an optional tool, such as a verifier, or on the body of another function.

[10.1.7] **Terms.**

| Term | Meaning |
| --- | --- |
| Place | A location that holds a value: a local, a field of a place, the target of a reference or pointer, or an element (10.2.1) |
| Owner | The place currently responsible for dropping a value |
| Move | Transferring a value out of a place, leaving the place uninitialized |
| Drop | Ending a value, running its `Drop` impl if it has one, as at the end of a scope (10.4.7) |
| Loan | The record created by a borrow expression, naming the borrowed place and whether it is shared or mutable (10.11.2) |
| Origin | The set of loans or places a reference may borrow from (10.8.1) |
| Trap | Ending the program immediately; nothing further runs (section 10.23) |

### 10.2 Places, values, and initialization

Every value lives in a place, every place has an initialization state at every point of a function, and the compiler tracks those states statically.

[10.2.1] **Places.** A place is one of:

- a local variable or parameter
- a field projection `p.f` or a tuple projection `p.0` of a place `p`
- a dereference `*r`, where `r` is a reference, a raw pointer, or a `*own`, and `*x` where the type of `x` implements `Deref` (9.7.10)
- an index projection `p[i]` of an array or slice
- the payload of a tagged union’s variant, reached by a pattern (10.17.3), or by borrowing a field, as `&u.f` (9.7.3)

Every place has a type.

[10.2.2] **Place and value contexts.** A place used where a value is needed is read: copied if its type is `Copy`, moved otherwise (10.4.1). A place used as the operand of `&`, `&mut`, assignment, or a field or index projection is not read.

[10.2.3] **Initialization states.** At each program point, every local, and every field path of a local, is initialized or uninitialized. The states are computed by forward dataflow over the function’s MIR. A place becomes initialized when it is assigned or bound, and uninitialized when its value is moved out. Where ways through the code join, it is initialized only if it is on every one of them (10.4.11).

[10.2.4] **Reading requires initialization.** Reading, borrowing, or moving a place that is uninitialized is a compile error. `x: T;` declares `x` uninitialized, and a later assignment initializes it.

[10.2.5] **Storage.** A local’s storage exists from its declaration to the end of its block. Ending a local’s storage while a loan of it is live is an error (10.11.6). Every local can be borrowed, and a borrowed local has an address.

[10.2.6] **Temporaries.** A value expression used in a place context, as in `&f()` or calling a method that takes `&Self` on `make()`, is stored in a temporary place.

- A temporary lives until the end of the statement that contains it. Temporaries that end together do so in the reverse of the order they were created.
- **Parts that may not run.** A temporary made in a part of an expression that runs only on some paths ends once the value of that part is computed, since nothing at run time records whether it was made (10.4.11). These parts are the right side of `and`, `or`, and `catch`, an arm of a `match`, and the arguments in `x?.f(…)`. The final expression of a block is one too, whether or not the block always runs. So the value of such a part cannot borrow from a temporary made in it.
- **Extension.** When a declaration’s initializer is directly `&e` or `&mut e` of a temporary, or such a borrow appears directly as a field of a struct, tuple, or array literal that is the initializer, that temporary lives until the end of the enclosing block. No other rule extends a temporary.
- `&mut` of a temporary is allowed, so a string literal gives `&mut &str`.
- **Conditions.** Temporaries created in a `bool` part of a condition (9.11.10) end as soon as that part is decided. Temporaries created in the scrutinee of `match`, in a binding part `p := e` of a condition, or in the iterator of a `for`, end after the whole construct, or after each iteration for a `while`, except that the `else` branch of an `if` runs after they end.

[10.2.7] **Promotion.** `&e`, where `e` is a constant expression whose type is `Sync` and contains no `UnsafeCell` and nothing with a `Drop` impl, is promoted to static data. The reference has origin `'static` (10.18.4). A constant expression is a literal, a named constant or a field of one, a parameter known at compile time, a function, a `comptime` expression, or a struct, tuple, array, union, or range literal made only of these. A `&` of one is one as well, and so is one that is coerced to an optional, a result, a slice, or an `any(…)` behind a reference. Anything that runs code or could trap is not, so `&(1 + 2)` is a temporary and `&comptime (1 + 2)` is static data.

[10.2.8] **Expression statements.** The value of an expression statement `e;` is a temporary, dropped at the end of the statement (10.4.7).

[10.2.9] **Blocks.** A block’s result value is moved out of the block, then the temporaries of its final expression end, and then the block’s locals are dropped.

### 10.3 Copying and moving

A type is `Copy`, or it moves. `Drop` says what else happens when a value that moves is dropped.

[10.3.1] **The two kinds.**

| Kind | How a type gets it | Using a place of the type | Dropping a value |
| --- | --- | --- | --- |
| `Copy` | `impl Copy for T {}`, or built in (10.3.3) | copies | does nothing |
| Everything else | the default | moves | runs its `Drop` if it has one, then drops its parts (10.4.9) |

[10.3.3] **`Copy`.** A type is `Copy` when:

- it is built in as `Copy`: integer and floating-point types, `bool`, `char`, `void`, `never`, vectors (5.9.3), shared references `&'o T`, raw pointers, and function types; or
- it is an array, or an anonymous struct (a tuple included) or union whose parts are all `Copy`, or a closure whose captures are all `Copy` (10.14.5); or
- it has `impl Copy for T {}`, every field is `Copy`, and it has no `Drop` impl. An impl that breaks either is an error at the impl. The impl of a generic type may be bounded, as `impl<T: type(Copy)> Copy for Option(T) {}` is, and the type is then `Copy` where the bounds hold.

`&mut T` is never `Copy`. Duplicating a value that moves is an explicit call, `Clone::clone` (6.4.22).

[10.3.9] **Generic parameters.** A body treats a value of a type parameter or an associated type as one that moves and may have a `Drop`, unless a bound promises `Copy`. It needs no bound to move, store, return, or drop one.

[10.3.10] **Trait objects.** A value of any type may become an `any(…)` whose traits it implements. Dropping one drops the hidden value through its vtable (10.5.7).

[10.3.11] **Asking.** `T is type(Copy)` tells whether a type is `Copy` (7.3). Its `TypeInfo` does not.

### 10.4 Moves, assignment, and dropping

A non-`Copy` value has exactly one owner, moving it transfers ownership, and the compiler decides statically, with no runtime flags, where every value is dropped.

[10.4.1] **Reading a place.** Reading a place of a `Copy` type copies its value. Reading any other place moves the value out and leaves the place uninitialized.

[10.4.2] **What can be moved out of.**

- A local, or any field path of a local held by value: a partial move. It takes the value apart: the fields that remain are values of their own, and each is dropped or moved as such. Allowed only where the fields are visible, and only if no type along the path has a `Drop` impl (10.5.6).
- Out of `*p`, or a field path of it, where `p` is a `*own` held by value. The block is freed where `p` would have been dropped, after any fields that remain.
- Never through a reference (`*r`), out of an index projection (`xs[i]`), or out of a static. Those use `replace`, `swap`, or `take` (10.4.4), or a destructuring pattern on a value the code owns.
- An array is moved out of element by element only through a destructuring pattern such as `[a, b] := pair;`.

[10.4.3] **Patterns.** Matching a place by value moves the parts it binds; a `_` in a pattern binds nothing and moves nothing. So `_ := x;` leaves `x` as it is, and `_ := f();` drops the result at the end of the statement, as an expression statement does. Matching through a reference binds references to the parts, with the origin of the scrutinee’s reference.

[10.4.4] **Functions of `core`.** These end, move, or exchange values:

| Function | Effect |
| --- | --- |
| `replace(p: &mut T, v: T): T` | Puts `v` in `*p` and returns the old value |
| `swap(a: &mut T, b: &mut T)` | Exchanges `*a` and `*b` |
| `take(p: &mut T): T` | Returns the old value and leaves `T::default()`; requires `T: type(Default)` |
| `leak(x: T)` | Ends `x` and runs nothing, for `x` or anything inside it (10.6.1) |
| `@destruct(x)` | Ends `x` without its own `drop`, and gives its fields, which keep theirs (10.5.9) |

[10.4.5] **Assignment.** `p = v` evaluates `v` before it finds `p` (9.1.2), then:

- if `p` is initialized, it drops the old value and writes `v`.
- if `p` is uninitialized, it writes `v` and drops nothing.
- if `p` is partially moved, the fields still initialized are dropped, then `v` is written.
- Assigning to a moved-out field of a partially moved value re-initializes that field, and the value is whole again once every field is initialized.

[10.4.6] **Compound assignment.** `p += v` is `p = (p + v)`, and the other compound operators use their own operator in the same way, except that `p` is found only once (9.1.3). The result of the operator must have `p`’s type. A `p` whose type is not `Copy` is moved into the operator and gets the result, so `s += "x"` on a local works where `+` takes `s` by value, and may reuse its memory. Where the value cannot be moved out (10.4.2), as behind a reference, it is an error, and the type offers a named method instead.

[10.4.7] **Drop points.** A value is dropped:

- at the end of its local’s scope, if the local or any of its fields is still initialized there;
- when assignment overwrites it (10.4.5);
- before ways through the code join, when it is gone on another of them (10.4.11);
- where 10.2.6 ends it, for a temporary, or at the end of its statement, for the result of an expression statement.

[10.4.9] **Order.**

- At the end of a block, its locals and its registered deferred statements end in the reverse of their declaration order (10.7.3).
- Dropping a value calls its `drop`, if its type has a `Drop` impl, and then drops its parts: fields in declaration order, array and tuple elements from first to last, and a tagged union’s active payload alone.
- A function’s parameters are dropped at its end, after its locals, in reverse parameter order. Arguments are evaluated left to right. The returned value moves to the caller.

[10.4.10] **Moves in loops.** A value moved inside a loop body must be re-initialized before the next iteration can read it. Otherwise the next iteration’s read is an error.

[10.4.11] **Where ways join.** Where ways through the code join, a value that is there on some of them, and moved or not yet assigned on others, is dropped on the ways where it is there, just before they join. So nothing at run time records what was moved:

```
fn max<T: type(Ord)>(a: T, b: T): T {
    if a < b { b } else { a }
}
```

This drops `a` at the end of the first branch and `b` at the end of the second. It applies to the end of an `if` or a `match`, and to the start and the end of a loop. Several values are dropped in the order of 10.4.9.

- Each field that is moved or assigned on its own (10.2.3, 9.2.7) is a value of its own here. But a union, or a struct with a `Drop` impl, stays or goes as one: where the ways leave different parts of it, all that is left of it is dropped on each. Its own `drop` runs only where it is whole.
- A value that has to last longer, such as a lock guard, is moved only after the code that needs it.

### 10.5 Drop

`Drop` gives a type a destructor, which the compiler calls when a value of the type ends.

[10.5.1] **The trait.** `trait Drop { fn drop(x: &mut Self); }`. When a value is dropped (10.4.7), the compiler calls its `drop` and then drops its parts (10.4.9). Only the compiler calls `drop`: calling it, or taking it as a value, by name or through reflection, is an error, since the value would be dropped twice. `core::discard(x)` drops a value of any type now, whether or not it has a `Drop` impl.

[10.5.2] **Inside `drop`.** `x` is an ordinary `&mut` reference to a whole value, which stays where it is until its parts are dropped. So nothing is moved out of it. A part that has to be moved is exchanged with `take` or `replace` (10.4.4), and a field with no empty value to leave behind is a `?T`:

```
struct Worker { thread: ?JoinHandle(void) }

impl Drop for Worker {
    fn drop(w: &mut Worker) {
        if handle! := take(&mut w.thread) {
            handle.join();
        }
    }
}
```

A value assigned field by field (9.2.7) has its `drop` run only if every field is assigned. Until then, the assigned fields are dropped on their own.

[10.5.3] **Example.** `path` is dropped after the body:

```
struct File { fd: i32, path: String }

impl Drop for File {
    fn drop(f: &mut File) {
        sys::close_ignoring_errors(f.fd);
    }
}
```

[10.5.4] **Which types.** A struct or a tagged union that is not `Copy` (10.3.3) may implement `Drop`. The impl has exactly the parameters and bounds of the type, origin bounds included, so a type has a `Drop` impl for all of its arguments or for none. Generic code therefore knows whether a value has one, and the answer never depends on an origin, which code generation does not see (10.15.1).

[10.5.6] **It stays whole.** A field cannot be moved out of a value whose type has a `Drop` impl, by a path or by a pattern, since `drop` would then see it missing. The fields may be read, borrowed, assigned, and exchanged. A pattern never ends such a value: one that binds only `Copy` parts copies them, and `drop` still runs.

[10.5.7] **Trait objects.** Dropping an `any(…)` runs the drop glue of the hidden type through the vtable. A value’s drop glue is its `Drop` impl and those of everything inside it.

[10.5.8] **Failure in cleanup.** `drop` returns nothing and cannot report an error. A type whose cleanup can fail offers a function that does the part that can and returns the error, as `finish(w: Writer): void!IoError` writes what a `Writer` still has before it is dropped at its end (11.15.7), and a `Drop` that does the safe thing for callers that do not use it: a file closes, and a transaction rolls back.

[10.5.9] **`@destruct(x)`** ends `x` without running its type’s `drop`, and gives its parts as they are, moving `Copy` parts too. A struct gives an anonymous struct with the same field names in the same order, a tuple gives itself, and a tagged union gives an anonymous union with the same variants. It is as if the type had been declared without its `Drop` impl: each part keeps its own `Drop` and is dropped as usual. A function that finishes a value in another way uses it:

```
struct Transaction { conn: Connection, ops: List(Op) }

impl Drop for Transaction {
    fn drop(tx: &mut Transaction) {
        tx.conn.rollback();
    }
}

impl Transaction {
    pub fn commit(tx: Transaction): void!DbError {
        .{ conn, ops } := @destruct(tx);
        return conn.send(&ops);
    }
}
```

- Every field must be visible where it is written.
- `x` is a struct, a tuple, or a tagged union. Any other type is an error, and so is an open union (5.3.8).
- When the type of `x` is a type parameter, the call is checked with that parameter filled in (7.2.5), and its parts are reached through reflection: `@field(@destruct(x), f.name)`.
- It is safe, as `leak` is (10.6.1). What only the skipped `drop` would have released, such as a block behind a raw pointer, leaks unless the code releases it.

### 10.6 Leaking

[10.6.1] **`leak(x)`** ends `x` without running `drop` for `x` or anything inside it. It is safe and usable anywhere, and a deliberate leak is visible in the source. A leaked `List(File)` leaks its files and its buffer.

[10.6.2] **Leaks cannot be ruled out,** because a cycle of shared handles leaks what it points to (10.19.6). So a value’s `drop` is not guaranteed to run. **Unsafe code must never rely on a value’s destructor running.**

### 10.7 `defer` and `errdefer`

A deferred statement runs when control leaves its block by any path that does not trap; an `errdefer` runs only when that path returns a failure from the function.

[10.7.1] **Syntax.** `defer s;` or `defer { … }`; `errdefer s;`, `errdefer { … }`, or `errdefer |r| s;`, which binds the failing return value (10.7.13).

[10.7.2] **Registration.** A deferred statement belongs to the innermost block that contains it. It is registered when control reaches it. One never reached never runs.

[10.7.3] **When it runs, and in what order.** A registered `defer` runs when control leaves its block: by falling off the end, `break`, `continue`, `return`, a `try` that propagates, or a labeled exit passing through the block. A block’s locals and its registered deferred statements form one stack, unwound in reverse declaration order. When an exit leaves several blocks, the innermost block unwinds first.

[10.7.4] **Evaluated at exit.** A deferred statement is evaluated when it runs, not when it is registered. Its names refer to the places as they are at that moment, including later assignments.

[10.7.5] **Loops.** A deferred statement in a loop body runs at the end of each iteration that registered it, including iterations ended by `continue` or `break`.

[10.7.6] **It must complete normally.** A deferred statement cannot contain `return`, a `break` or `continue` that targets a loop outside it, or a `try` that propagates out of it. It may trap; a trap ends the program and nothing else runs (section 10.23).

[10.7.7] **Returned values.** `return e;` evaluates `e` and moves it into the return slot, then runs the deferred statements, then returns. A deferred statement cannot change the returned value. If `e` borrows a place that a deferred statement writes, that is a borrow conflict (10.7.9).

[10.7.8] **Moves.** A deferred statement may move what it names, as `defer f.close();` does. If a place it names is moved, or maybe moved, at an exit where it may run, that is an error at the move, naming the exit. A value whose cleanup should stop once it is handed over needs no `defer`: its `Drop` follows the value. `defer` and `errdefer` are for values with no `Drop`, as the handles of C libraries are:

```
fn make_pipeline(device: VkDevice): Pipeline!VkResult {
    layout := try create_layout(device);
    errdefer unsafe { vkDestroyPipelineLayout(device, layout, .none) };
    handle := try create_pipeline(device, layout);
    return Pipeline { layout, handle };
}
```

If `create_pipeline` fails, the layout is destroyed. On success, the pipeline takes it over.

[10.7.9] **Borrow checking.** At each exit where it runs, a deferred statement is a use of every place it names, in the mode it uses them (section 10.11). A loan that conflicts with that use must end before the exit.

[10.7.11] **`errdefer` needs a failure.** `errdefer` may appear only in a function or closure that returns a `?T` or a `T!E`. It runs when that function returns `.none` or an error while the `errdefer`’s block is active.

[10.7.12] **What counts as a failure.** A `try` that propagates is a failure, known statically. For an explicit `return e`, the tag of the returned value is tested.

[10.7.13] **Binding the failure.** `errdefer |r| s;` binds `r: &R`, where `R` is the function’s return type, to the value being returned. It is valid for the duration of `s`.

[10.7.14] **What doesn’t run an `errdefer`.** Falling off the end of its block, `break`, `continue`, a successful return, and a trap.

[10.7.15] **Closures and comptime.** A deferred statement inside a closure belongs to the closure’s body. Deferred statements behave the same in comptime evaluation.

[10.7.17] **Scope of names.** A deferred statement can name only what is in scope where it is written, not locals declared after it.

[10.7.18] **Labeled breaks with values.** `break :name v` evaluates `v`, runs the deferred statements of every block it leaves, then delivers `v`.

### 10.8 References and origins

Every reference type carries an origin, which says what it may borrow from. A signature names origins after the function’s own parameters, so it reads as “this result borrows from that argument”.

[10.8.1] **Reference types.** `&'x T` is a shared reference and `&mut 'x T` a mutable one. An origin is written as:

- `'x`, the origin of the parameter `x`, or `'x.f`, that of one field of what `x` borrows (10.8.2);
- `'o`, an origin parameter (section 10.9);
- `'static`.

A type with origin parameters takes them as arguments, as in `Iter(T, 'xs)`, and so do `any(Format, 'x)`, `some(Format, 'x)`, and the bound `T: type('static)`. Inside a function body, origins are inferred as sets of loans and are normally not written. Underneath, an origin in a signature is a universally quantified lifetime that is usually named after a parameter.

[10.8.2] **What `'x` names.**

- If `x` is a reference, `'x` is that reference’s origin: what `x` borrows from, not the slot holding `x`.
- If `x`’s type has origin parameters, `'x` stands for all of its origin arguments.
- `'x.f` is only the part of `'x` that is in the field `f` of what `x` refers to, and longer paths, as `'w.physics.bodies`, narrow further.
- The name after `'` is that of a run-time parameter of the function type, closure, or function the origin is written in, and the parameter is declared by a plain name, not a pattern.
- Naming a parameter that carries no origin, such as a by-value `String`, is an error.
- An origin parameter `'o` and a parameter `o` of one signature are an error, and `'static` is never an origin parameter.
- Origin names bind to parameter positions, so an impl or a function type may rename parameters freely.

[10.8.3] **Examples.**

```
fn first<T>(xs: &[T]): ?&'xs T
fn get<K, V>(m: &Map(K, V), key: &K): ?&'m V
fn longer<'o>(a: &'o str, b: &'o str): &'o str
fn spawn(w: &mut World, at: Vec2): &mut 'w.players Player
```

At a call, `'w.players` becomes a loan on the matching place of the caller’s argument, so the caller can still use the other fields of `world` while the result lives (10.11.7). A result that may borrow from several places has an origin parameter, as `longer` has. Where the places are fields, a `where` says what flows into it (10.9.4):

```
fn pick<'o>(w: &mut World): &mut 'o Player where 'w.players: 'o, 'w.reserves: 'o
```

[10.8.4] **Visibility of paths.** A signature can name only fields that are visible wherever the function is visible, so that renaming a private field breaks no other code. A public function that borrows from a private field names the whole parameter instead. A library splits borrows of private fields with a function that returns a tuple, every element with the origin `'w`. That is sound because the callee proved the parts disjoint:

```
pub fn split(w: &mut World): struct { &mut 'w List(Player), &mut 'w Hud }
```

[10.8.5] **Elision.** When a signature leaves the origins of its result unwritten:

- if exactly one parameter carries origins, the unwritten origins are every origin that parameter carries;
- if none does, they are `'static`, since there is nothing else to borrow from;
- otherwise writing them is required.

There is no special case for a first parameter or receiver, which is an ordinary parameter. The same rule fills unwritten origin arguments of types in the result, such as `fn iter(xs: &[T]): Iter(T)`, which means `Iter(T, 'xs)`.

A parameter of type `T`, or with `T` inside its type, carries no origin on that account: whatever origins `T` holds are part of `T`. So `fn get<T>(xs: &[T], other: T): &T` borrows from `xs`.

The same holds for `Self`, in an impl as in a trait: whatever origins the type holds are part of `Self`. So in an impl for `Guard(T, 'o)`, `fn deref(x: &Self): &T` borrows from `x` alone, as the trait’s method does, and a result that borrows for `'o` writes it.

Elsewhere, an unwritten origin means:

- in a parameter’s type, an origin of its own, separate from every other;
- in an impl’s header, every origin (10.13.3);
- in the type of a constant or a static, `'static`, as in `const NAME: &str = "hex";`;
- in a function body, an inferred one (10.8.1);
- in a field, in the type that an alias is a name for, and in a type that code gives (10.15.11), `'static` for a trait object (10.13.6), and an error for any other type;
- anywhere else, an error.

[10.8.6] **`'static`.** `'static` is the origin of static data (section 10.18). A `&'static T` can be used as `&'o T` for any `'o`.

[10.8.7] **Reborrowing through references.** Borrowing through a shared reference `r: &'o T`, as in `&(*r).f`, may produce the origin `'o`, because shared references are `Copy` and the data outlives `r` itself. Borrowing through a mutable reference produces a reborrow tied to the loan `r` holds (10.11.6).

[10.8.8] **Optional references.** `?&'o T` stores `.none` as 0 (5.7.3) and has the same origin rules as `&'o T`.

[10.8.9] **Unsized referents.** References to slices `[T]`, `str`, and trait objects `any(…)` are wide pointers. Their origins follow the same rules.

### 10.9 Origin parameters, bounds, and well-formedness

Lifetimes come back in exactly two places, data flowing from one parameter into another and types that hold references, and there they are written as origin parameters.

[10.9.1] **Origin parameters on functions.** A function declares one when data flows between parameters:

```
fn push_ref<'o>(v: &mut List(&'o str), s: &'o str) {
    v.push(s);
}
```

Nothing about `s`’s own origin says it may be stored inside `*v`; the relationship spans two parameters, and per-function checking (10.1.6) cannot infer it. The caller chooses `'o`, almost always by inference. The body may assume nothing about `'o` beyond what the signature states.

[10.9.2] **Origin parameters on types.** A type that holds references declares origin parameters, and every use fills them, usually by inference or elision (10.8.5):

```
struct Iter(T: type, 'o) {
    rest: &'o [T],
}

fn iter(xs: &[T]): Iter(T) {
    return Iter { rest: xs };
}
```

[10.9.3] **Fields name only origin parameters.** A field’s type may name origin parameters and `'static`, never other fields. So a struct cannot hold a `String` and a `&str` into it: moving the struct would invalidate the reference whenever it points into the struct’s own data. Self-referential structs are deliberately not supported.

[10.9.4] **Outlives bounds.**

| Bound | Meaning |
| --- | --- |
| `'a: 'b` | every loan in `'a` is live wherever `'b` is live: `'a` outlives `'b`; in a `where`, either side may be any origin, as in `'w.players: 'o` |
| `T: type('o)` | every origin inside `T` outlives `'o` |
| `T: type('static)` | `T` holds no borrows except static ones |
| `where Self::Item: type('o)` | the same, for an associated type (7.4.2) |

`T: type('static)` is required wherever a value must stand on its own: downcasting and type ids (10.13.7), spawning threads (10.24.3), and trait objects stored without an origin (10.13.6). An outlives bound that is part of a constraint constant or of a trait’s required list is required wherever that constant or trait bounds a type (5.6.9).

A bound on `T` says nothing about the associated types of `T`. A closure that holds no borrow may still have one in its result type, so code that needs a result to stand on its own says so: `where F::Output: type('static)`.

[10.9.5] **Well-formedness.** A type is well-formed when every `&'a T` in it has `T: type('a)`, every `&mut 'a T` in it has the same, and every type with origin parameters satisfies its declared bounds.

[10.9.6] **Where it is checked.** Everywhere. Each type in a function must be well-formed with its actual origins, and each bound must hold, at every point where they are used. This covers types that are written and types that are inferred: those of locals, temporaries, and fields assigned to, every type argument, the `Self` and the signature of every function called, and both sides of every coercion.

In exchange, a function body may assume that its `Self` and the types in its signature, as they are written there, are well-formed, since every caller has checked exactly that. It assumes nothing else.

[10.9.7] **Bounds on types.** A type’s declared bounds, such as `struct Ref(T: type('o), 'o)`, are implied inside its impls and checked wherever the type is written with actual arguments.

A reference in a field states its bound with nothing written: a field `x: &'o T` gives the type the bound `T: type('o)`, and so does a field whose own type holds such a reference. A bound that another type declares is not passed on this way, and is written again.

[10.9.8] **Origin arguments are explicit or inferred, never defaulted.** A type with origin parameters written without origin arguments in a signature takes them from elision (10.8.5), or is an error where elision does not apply. Inside a body, they are inferred.

### 10.10 Subtyping and variance

Among run-time types, the only subtyping is between origins; types of types convert as 5.6.8 says; function types are invariant in their origins.

[10.10.1] **Origins.** Underneath, an origin is a set of loans, and `'a` is a subtype of `'b` when its set is contained in that of `'b`: a reference that borrows from `x` alone can be used where one that may borrow from `x` or `y` is expected, because a smaller set is a stronger promise. `'static` is contained in every origin. Rust needs explicit `'a: 'b` bounds for this; here it is set inclusion.

[10.10.2] **Variance.**

| Type | In its origin | In its pointee or argument |
| --- | --- | --- |
| `&'o T` | covariant | covariant |
| `&mut 'o T` | covariant | invariant |
| `*T` | none | covariant |
| `*mut T` | none | invariant |
| `UnsafeCell(T)` | none | invariant |
| `[T; N]`, `[T]`, tuples, `*own T` | none | covariant |
| function types | invariant | invariant (10.10.3) |
| `any(…, 'o)` | covariant | none |
| `some(…, 'o)` | invariant | invariant |
| user types | inferred from fields | inferred from fields |

`&mut` must be invariant in `T`: otherwise a `&mut` to a list of strings borrowed from `a` could be used as one to a list of strings borrowed from `a` or `b`, and code could push a borrow of `b` into a list the caller thinks holds only borrows of `a`.

[10.10.3] **Function types never convert** to one another, and the origins of the parameters and the result count as much as their types. Contravariant parameters are what Rust’s issue #25860 exploits (10.26); with this rule and 10.9.6, that hole cannot occur. An `unsafe fn` coerces to an `unsafe fn(…)` type, and calling it or a value of that type requires `unsafe`. An `unsafe extern "C" fn` coerces to an `extern "C" fn(…)` type, since calling any value of that type requires `unsafe` (10.22.17).

[10.10.4] **Variance of user types.** A type parameter or origin parameter is covariant if every use of it in the fields is covariant, invariant if any use is invariant or both co- and contravariant, and the inference runs to a fixed point over mutually recursive types. A parameter that appears in no field is invariant, and so is one that a field uses only to find its type, as in `T::Item` or as an argument of a type function (5.5.1). A container that owns its elements holds a `*T`, so that it is covariant as they are, and writes through `(p as *mut T)` (9.5.11), as the `Vec` of 10.16.3 does. One that gives out writes through `&` holds an `UnsafeCell`, which makes it invariant.

[10.10.5] **Where subtyping applies.** Subtyping is used at assignments, arguments, returns, and struct construction. It never applies to trait selection, which ignores origins (10.13.3).

### 10.11 The borrow checker

The borrow checker tracks loans per program point, the Polonius formulation, over each function’s MIR, and rejects any access that conflicts with a loan that is still live.

[10.11.1] **Where it runs.** On the MIR of each function body, after type checking and move checking. A generic body is checked once, for all its instances, unless it holds code that depends on its parameters (7.2.5). Such a body has no complete MIR until those are filled in, so its moves and borrows are checked with them filled in, over the whole body (10.15.4). Checking uses other functions only through their signatures.

[10.11.2] **Loans.** Each borrow expression creates a loan: `&p` a shared loan on `p`, `&mut p` a mutable loan on `p`. A reborrow through a reference, `&*r`, `&mut *r`, or `&(*r).f`, creates a loan on the place behind `r`.

[10.11.3] **Origins in bodies.** Every reference-typed value in a body has an origin: the set of loans it may carry. Copying or moving a reference, storing it in a field, and passing it to or returning it from a call propagate loans into origins, location by location. Assigning to a local that holds a reference replaces its origin; the old loans no longer flow through it.

[10.11.4] **Liveness.** A loan is live at a point if some value whose origin contains it may be used later on some path from that point. Liveness is computed per point, so a loan that flows into a returned reference on one branch is not live on another branch that does not return it.

[10.11.5] **Overlap.** Two places overlap when one is a prefix of the other. Distinct fields of a struct are disjoint. Index projections `xs[i]` overlap all of `xs`, except that projections of a `[T; N]` by different comptime constant indexes, and different fixed positions of a slice or array pattern, are disjoint. Every payload of a tagged union overlaps the union itself; every field of a raw union overlaps every other. Places reached through different references are disjoint.

[10.11.6] **Conflicts.**

| Access to a place overlapping a live loan | Live shared loan | Live mutable loan |
| --- | --- | --- |
| Read or copy | allowed | error, unless through that loan |
| Shared borrow | allowed | error, unless reborrowing through that loan |
| Write, mutable borrow, or move | error | error, unless through that loan |
| End of storage | error: “does not live long enough” | same |

While a reborrow `&mut *r` is live, `r` itself can be used only through the reborrow. When the reborrow’s loan ends, `r` is usable again. Writing through, or mutably reborrowing through, a shared reference is always an error.

Assigning to a place, and the end of its storage, touch the place alone, not what a reference in it points at. So a reborrow through `r` may outlive `r`, and `cur = cur.next_node();` walks a list while the new `cur` borrows through the old one. After an assignment to `r`, `*r` is a different place. An old value that the assignment drops is dropped as 10.11.18 says.

[10.11.7] **Calls.** At a call, each result origin is computed from the arguments:

- `'x`, for a reference argument, becomes that reference’s origin.
- `'x.f`, for an argument that is a borrow expression `&mut p` written at the call, or a receiver borrowed for it, becomes a new loan on `p.f`, and the argument’s own loan on `p` ends at the call unless another result origin names `'x`. For an argument that is an existing reference `r`, it becomes a reborrow on `(*r).f`, which keeps `r`’s loans live as long as it lives.
- For a parameter with a field list (section 10.12), the argument’s loan is on the listed fields alone, and `'x` is their loans.
- An origin parameter becomes the smallest set of loans that satisfies the signature at that call.
- Well-formedness of the instantiated signature is checked (10.9.6).

[10.11.8] **Borrows for a call** are made after all its arguments have their values (9.1.5). So `v.push(v.len())` is accepted, since `v` is borrowed mutably only once the length is known, and `f(&mut v, &v)` is rejected. No borrow is ever reserved ahead of its use.

[10.11.9] **Reborrowing at calls.** Passing a `&mut` reference as an argument reborrows it rather than moving it. Declaring `s := r;` moves it, since `&mut` is not `Copy`.

[10.11.10] **Returns.** A returned reference’s origin must be contained in the declared result origin, expressed through the parameters. Returning a borrow of a local, a temporary, or a by-value parameter is an error at the `return`.

[10.11.11] **Problem case #3 is accepted.** Because liveness is per point, this compiles:

```
fn get_or_insert<V: type(Default)>(m: &mut Map(u32, V), k: u32): &'m V {
    if v! := m.get(&k) {
        return v;
    }
    m.insert(k, V::default());
    return m.get(&k) catch @panic("it was just inserted");
}
```

On the branch that returns `v`, the loan from the first `get` lives as long as the result; on the other branch it is dead, so `insert` may borrow `*m` mutably. The conformance suite fixes this behaviour.

[10.11.12] **Matches.** From the evaluation of a `match` scrutinee or a binding condition’s place until an arm is chosen, the scrutinee is shared-borrowed, with every reference it is reached through, so a guard can change neither. A pattern that binds by reference creates loans on the payload places it binds, and `&u.f` one on the payload of `f`.

[10.11.13] **No special library types.** `Deref` and `DerefMut` calls borrow the whole value, like any other call, and no library type gets special treatment from the borrow checker. To borrow two fields of what a guard refers to at once, borrow it whole first: after `r := &mut *g;`, `&mut r.left` and `&mut r.right` are disjoint. The error for two overlapping `deref_mut` borrows suggests this line. A `*own` is not a library type: its `*p` is a place, so the fields of what it points at are disjoint without that line (10.20.7).

[10.11.14] **Reflection.** `@field(x, f)` is a projection to the field `f` describes, so it is disjoint from the other fields as `x.name` is (10.15.6).

[10.11.15] **Raw pointers.** Creating, copying, and dereferencing raw pointers creates no loans. A reference created from a raw pointer inside `unsafe`, as in `&*p`, receives an origin inferred from its uses with no other constraint, and the `unsafe` code is responsible for its validity (10.21.7).

[10.11.16] **Statics.** A static can never be assigned or mutably borrowed (10.18.2). Borrowing it creates no loan; its references have origin `'static`.

[10.11.17] **Diagnostics.** A borrow error names the places involved, the point where the loan was created, the conflicting access, and the later use that keeps the loan live, in the program’s own names: “`world.items` is used here while `items`, used below, still borrows it”. When a call is rejected because it borrows more than the function uses, the compiler reads the function’s body and suggests the field list or the origin path that would let the call through (10.12.1, 10.8.2). That analysis only words the message: whether a program compiles never depends on another function’s body (10.1.6).

[10.11.18] **Drops.** Dropping a value held in a place `p` is checked as these accesses, in order:

- if its type has a `Drop` impl, a mutable borrow of `p`, by a call that uses the origins 10.16.2 lists;
- a drop of each part that is still initialized, and of what a `*own` points at;
- the end of the storage of `p`, and of the block of a `*own`. What a reference or a raw pointer inside `p` points at does not end.

### 10.12 Field lists on parameters

A parameter can say which fields of a struct a call borrows, so callers can keep using the rest.

[10.12.1] **Writing one.** `&mut T::{f, g}` or `&T::{f, g}`, as the type of a parameter, is a `&mut T` or `&T` of which the function uses only the listed fields. An entry may be a field path, as in `World::{players, physics.bodies}`.

```
impl World {
    fn play_sound(w: &mut Self::{audio}, at: Vec2) {
        w.audio.play(at);
    }

    fn update(w: &mut Self) {
        for p in w.players.iter_mut() {
            w.play_sound(p.pos);
        }
    }
}
```

[10.12.2] **It is not a type.** The parameter’s type is the plain reference, and only the borrow checker reads the list. Coercions, inference, trait selection, and reflection never see it. A field list appears nowhere else: not in a result, a field, a local, a type argument, or a function type.

[10.12.3] **At a call,** the loan made for the argument covers only the listed fields (10.11.7), so in `update` the loan on `w.players` and the call do not conflict. A reference passed on needs only the listed fields to be free.

[10.12.4] **Inside the function,** the fields not listed count as moved out for the whole body. So reading, writing, or borrowing one, or using the reference whole, is an error, and passing the reference to a parameter that lists no more than these fields is not.

[10.12.5] **With origins.** The list says what the call uses while it runs, and the origin of the result what stays borrowed after it. `fn spawn(w: &mut Self::{players, stats}, at: Vec2): &mut 'w.players Player` leaves `stats` free as soon as it returns. A result with the origin `'w` borrows every listed field.

[10.12.6] **Which structs.** `T` may be any named struct, generic ones included, as `Table(K, V)::{rows}` is. It must not be a type parameter, a union, or a trait object, and the methods of a trait and of its impls take no field lists.

[10.12.7] **Visibility.** Every listed field must be visible wherever the function is visible (10.8.4).

[10.12.8] **As a value,** the function is called without the list, so `play_sound` coerces to `fn(w: &mut World, at: Vec2)`. A call through it borrows the whole argument, which is always enough.

### 10.13 Traits and trait objects

A trait method’s signature, origins included, is the contract generic code relies on; trait selection never looks at origins, so the trait solver needs no lifetime reasoning at all.

[10.13.1] **Impls match the trait exactly.** An impl method’s signature must equal the trait’s after substituting `Self` and the trait’s parameters, up to renaming parameters: the same origins, and no `where` clauses the trait method lacks. An impl cannot tie its result to more places than the trait allows. If it could, generic code that sees only the trait would hold two borrows that alias.

[10.13.2] **Origins in trait methods** name the method’s own parameters, exactly as in free functions. Traits never take origin parameters for this.

[10.13.3] **Selection ignores origins.**

- An impl header cannot name a specific origin: `impl Trait for &'static str` is an error.
- An impl’s bounds may hold origin bounds, as `impl<T: type('static)> Resource for Rc(T)` does. They play no part in finding the impl. Wherever the impl is used, the borrow checker then requires them to hold.
- An impl for a type containing references holds for every origin, and its body is checked with those origins universally quantified.
- Hexlang has no specialization, so there is nothing for origins to specialize on.

[10.13.4] **Associated types may use the impl’s origin parameters:**

```
impl<T: type, 'o> Iterator for Iter(T, 'o) {
    const Item: type = &'o T;

    fn next(it: &mut Self): ?Self::Item {
        if it.rest.len() == 0 {
            return .none;
        }
        first := &it.rest[0];
        it.rest = &it.rest[1..];
        return first;
    }
}
```

`first` borrows through the shared reference `it.rest`, so its origin is `'o`, not `'it` (10.8.7).

[10.13.5] **Associated types that borrow from a method’s parameter** use parameterized associated constants. This is what Rust’s GATs provide, without the `where Self: 'a` bound, because the origin is always filled with that of a real parameter:

```
trait LendingIterator {
    const Item('o): type;
    fn next(it: &mut Self): ?Self::Item('it);
}
```

An associated constant written with no origin parameter that names a reference type with no origin in scope is an error: “reference type needs an origin; no parameters are in scope here”.

[10.13.6] **Trait objects carry an origin.** `any(Format, 'o)` may hold borrows with the origin `'o`, and a value coerced to it must satisfy `T: type('o)`. An unwritten origin is filled as in every other type (10.8.5), so a parameter `w: &mut any(Write)` takes a writer that borrows. In a field it is `'static`, so an `any` stored long-term cannot hide a borrow unless its type says so.

[10.13.7] **Type identity requires `'static`.** Runtime type ids, and downcasting an `any` to a concrete type, require `T: type('static)` and a trait object whose own origin is `'static`. Type ids ignore origins (10.15.1), so downcasting would otherwise turn a borrow of a local into a `&'static`: an `any(Draw, 'o)` that hides a `Label('o)` would pass for one that hides a `Label('static)`.

[10.13.8] **Built-in impls take part in coherence.** `any(Trait)` implements `Trait` through the compiler. An `impl Trait for any` would cover `any(Trait)` too, so it is an error where a trait object implements `Trait` itself (8.4.1), and a blanket `impl<T: type> Trait for T` has no head to begin with (6.2.2). This closes Rust’s issue #57893 (10.26).

[10.13.10] **Core traits of the memory model.**

| Trait | Implemented by | Meaning |
| --- | --- | --- |
| `Copy` | impl, or built in (10.3.3) | using a place copies it |
| `Clone` | impl (6.4.22), or as 6.5.12 says | explicit duplication; never done by the language itself |
| `Drop` | impl (section 10.5) | the destructor |
| `Default` | compiler (6.5.6), or impl | `fn default(): Self`, used by `take` and `...` (9.9.6) |
| `Bits` | impl, or built in (10.17.9) | every bit pattern is a valid value, no padding |
| `Send`, `Sync` | compiler, or `unsafe impl` (10.24.1) | safe to move or share across threads |
| `Call`, `CallMut`, `CallOnce` | compiler for closures and functions, or impl (10.14.4) | callable through `&Self`, `&mut Self`, or `Self` |

### 10.14 Closures and function types

Closures capture each place path they use in the weakest mode they need, and function types name their own parameters, so no higher-ranked bounds exist.

[10.14.1] **Capture modes.** A closure captures each place path its body mentions from the enclosing function, in the weakest mode the body needs:

1. shared borrow, if the body only reads it, or copies it and its type is `Copy`;
2. mutable borrow, if the body writes it or borrows it mutably;
3. move, if the body moves it.

`move |…| …` forces every capture to move (or copy, for `Copy` types). Captures are created, as loans or moves, at the point where the closure expression is evaluated.

[10.14.2] **Capture by path.** Capturing paths rather than whole variables is what lets closures take part in split borrows:

```
world.entities.iter().for_each(|e| world.score += e.points);
```

The closure borrows only `world.score` mutably, which does not conflict with the shared borrow of `world.entities`. A path stops at a dereference of a raw pointer, at an index projection, and at a field of a union; the closure captures the place above it. A capture that moves stops at every dereference too, and at a field that cannot be moved out of its owner (10.4.2). So `move || send(file.name)` takes the whole `file` when its type has a `Drop` impl, and `move || send(r.name)` takes the reference `r`.

[10.14.3] **Origins of closures.** A closure’s type carries the union of the origins of its borrowed captures. Returning or storing a closure that borrows a local past the local’s scope is an ordinary “does not live long enough” error, fixed with `move`.

[10.14.4] **Call traits.** `Call(Args)` calls through `&Self`, `CallMut(Args)` through `&mut Self`, and `CallOnce(Args)` through `Self`. `Call` implies `CallMut`, which implies `CallOnce`. For a closure, the compiler implements the strongest one its body allows, and those it implies: a body that moves a capture out implements only `CallOnce`; one that mutates a capture implements `CallMut`; otherwise `Call`. For a type of your own, an impl of one supplies the weaker ones (6.5.5). A `*own` of a closure is called as the closure is, `any(move fn(A): R)` included. Declared functions and values of function types implement all three, unless calling them is `unsafe`, as it is for an `unsafe fn` and for any value of an `extern "C" fn` type (10.22.17).

[10.14.5] **Copying closures.** A closure is `Copy` exactly when all its captures are `Copy` (shared borrows are `Copy`; mutable borrows are not). Dropping one drops its captures.

[10.14.7] **Function types.** `fn(x: &T): &'x U` names its own parameters, so an origin `'x` means “whatever `x` borrows from on each call”. That quantifies over every call by construction, which is the job Rust’s `for<'a>` does:

```
fn apply(f: fn(x: &Node): &'x Value, n: &Node): &'n Value {
    return f(n);
}
```

A function type may have origin parameters only by naming ones declared on an enclosing item. Function types are invariant (10.10.3).

[10.14.8] **Closure bodies.** A closure’s body is checked as that of a function whose first parameter is the closure itself, which it takes as its strongest call trait does: `&Self`, `&mut Self`, or `Self` (10.14.4). The captures are fields of that parameter. An origin from outside the closure outlives its body, as an origin in a function’s signature outlives the function’s. Where a function type or call trait bound is expected and states the result’s origin, that origin applies. Otherwise it is inferred from the body, and a result borrowed from a parameter gets that parameter’s origin. For one borrowed through a capture, the rules for any function give the rest (10.8.7):

- through a capture that is a `&`, the result may have the origin of that reference;
- through a capture that is a `&mut`, or from a value the closure owns, the result borrows the closure.

```
mut next := || &mut buf;
a := next();
b := next();      // an error if `a` is used after this, since `a` borrows `next`
```

A bound such as `type(mut fn(): T)` needs one `T` that is right for every call. So a closure whose result borrows the closure can be called directly, but does not meet that bound. It can take what it lends as an argument instead, as in `fn(buf: &mut List(u8))`, or be a type with a trait whose method names the borrow, as in `fn next(r: &mut Self): &mut 'r [u8]`.

[10.14.9] **Coercion to function types.** A declared function, and a closure with no captures, coerces to a function type of the same signature: one whose every call would be a right call of it. A closure that becomes an `extern "C"` one, whose signature must be FFI-safe, is compiled with C’s calling convention. A declared function keeps its own convention. A closure with captures coerces to neither; it is passed through a call trait bound or an `any(fn(…), 'o)`.

[10.14.11] **Declared functions** have types of their own, as closures do. The type of `double`, used as a value, says which function it is, and the value holds nothing else. So it has no size and is `Copy`, calling it is a direct call, and a generic function that is given it is compiled for it. The type cannot be written, and diagnostics show it as `fn double`. A variable that holds one function and later another is given a function type:

```
mut f: fn(i32): i32 = double;
f = half;
```

[10.14.10] **Choosing captures.** There is no capture list. A block around the closure chooses how it gets each value, and shadowing keeps the names. Here `s` is a thread scope (10.24.4):

```
s.spawn({
    config := &config;
    jobs := jobs.clone();
    move || run(config, jobs)
});
```

### 10.15 Generics, comptime, and reflection

Origins exist only for the borrow checker: compile-time code carries those of the types it works with, but neither it nor reflection sees one, and inside a generic body every origin that arrives through a type argument is opaque.

[10.15.12] **Compile-time code runs first.** A body is taken in two steps. First, its compile-time code runs, with the parameters that it depends on filled in (7.2.5), and leaves a body with none in it. Then that body is checked by the rules of this chapter, as if it had been written so, and only what was checked ever runs. So compile-time code cannot make a program unsafe, and all that has to hold for that is this:

- What is left is checked whole, and not only the parts that were decided (10.15.4).
- It is checked against the signature that callers see, `some(…)` included, since callers know nothing else (10.1.6).
- A type parameter that is not filled in changes nothing in what is left. It is one without `Reflect`, and no code may depend on what that is (7.2.7).
- What the first step hands to the second is a value that a constant could hold. It has no pointer into memory that ends with the step (10.15.9), and shares nothing that is not `Sync` (10.18.8).

[10.15.1] **Origins are carried, not seen.** A type that is a value has its origins, and keeps them wherever compile-time code puts it: in a list, a `Field`, or another type. But everything that the code can ask gives the same answer for every origin:

- `&'a i32 == &'b i32` holds at comptime;
- `is` and the choice of an impl do not depend on an origin, since no impl does (10.13.3);
- `@typeinfo` gives the types of fields with their origins, and nothing tells what those are.

In the program itself origins are erased: nothing is monomorphized per origin, and an instance is identified by its types without them.

An origin in a function type that names one of that type’s own parameters is not erased, since it names a position and no loan. So `fn(x: &i32, y: &i32): &'x i32` and `fn(x: &i32, y: &i32): &'y i32` are two types everywhere: for comptime code, instances, impls, and type ids.

[10.15.2] **Opaque origins.** Inside a generic body, every origin that arrives through a type argument is universally quantified and related to nothing, except by the bounds the item declares. If a `comptime if` refines `T` to `&i32`, that reference has an opaque origin. Comptime code may inspect types freely, but it can never create a relationship between origins.

[10.15.3] **Why this is required.** If comptime code could branch on origins, whether a program borrow-checks would depend on how it is instantiated, and the per-body check (10.11.1) would fail. 10.15.2 and 10.13.7 together keep reflection from opening a borrow hole.

[10.15.4] **Generic bodies.** Move checking and borrow checking treat type parameters abstractly: a `T` without `Copy` is moved, and dropping one may run code. A body that holds code which depends on some of the item’s parameters is checked with those filled in instead (7.2.5, 10.11.1), with the opaque origins of 10.15.2, and stays abstract in the others.

[10.15.5] **Checks that depend on instances.** A few properties are checked per instance, and an error is reported at the call that supplies the arguments: those of 7.0.5.

[10.15.6] **Reflection and places.** `@field(x, f)` is the place `x.name` of the field `f` describes: it moves, borrows, and conflicts exactly like a written field access, so split borrows work through reflection. Which fields `@field`, `@construct`, and `@offsetof` may reach is decided by 7.8.7.

[10.15.8] **Comptime evaluation follows this model.** Code run at compile time obeys every rule here: moves, drops, and the borrow checker. Undefined behaviour reached at compile time in `unsafe` code is reported as a compile error as 10.25.4 says.

[10.15.9] **Comptime memory.** The heap blocks made while computing a compile-time value end when it is finished, as a function’s locals end when it returns. So a value that then still holds a pointer into one is an error. The interpreter finds such a pointer by its provenance (10.21.9), whatever type holds it: a `List` that has allocated holds one, and an empty `List` does not. `ptr::make_static` keeps a block (10.18.7).

[10.15.10] **A computed type decides nothing.** A computed type is the result of a type function (section 5.5). It may be used wherever a type is, but it never picks an impl for generic code, guides inference, or proves anything about a borrow. A generic body knows it only by its declared bound, so what it needs of the type is in that bound (7.2.1). Without computed types, what remains is a complete type system, and every feature that adds to them must keep it so.

[10.15.11] **Origins of computed types.** An origin in a type is written, or comes with an argument. The code of a type function writes one for each reference that it makes, as a field does (10.8.5), and those of its arguments stay as they are:

```
fn View<'t>(T: type(Reflect)): type(Sized) {
    comptime s := @typeinfo(T).struct_type catch @panic("not a struct");
    struct_of(&s.fields.iter().map(|f| Field::def(f.name, Slice('t, f.ty))).collect<List(Field)>())
}

const Slice('t, T: type(Sized, Reflect, 't)): type(Sized, Reflect) = &mut 't [T];
```

For a field `name: &'static str` of `T`, `View<'t>(T)` has `name: &mut 't [&'static str]`. So:

- A computed type borrows only what its arguments borrow, or static data. That is all that generic code knows of one, and it holds for every argument.
- Where a call leaves out an origin argument, it is what one left out of any other type there is (10.8.5): with `fn view(self: &Self): View(P)`, the result borrows from `self`.
- A type function that gives a reference without an origin is an error at its name, with a note at the use. The same holds for any other code that gives a type outside of a function body, such as one written as an `if`. In a body, the borrow checker finds what such code leaves out.
- An argument that is no type, such as a `TypeInfo`, brings no origin from the declaration that the call is in.

A computed type that is known has the variance of any type like it (10.10.2), and one that is not is invariant.

### 10.16 Drop and borrows

Dropping a value whose type has a `Drop` impl uses every borrow inside it, except those of a type parameter that its declaration gives no way to look at.

[10.16.1] **The problem.** A `drop` might read through references inside its value, so those must still be valid when it runs. Here `score` is declared last, so it ends first:

```
mut refs := List::new();
score := 10;
refs.push(&score);
```

When `refs` is dropped, it holds a reference to a local that is gone. That is harmless, because dropping a list drops its elements, which for a reference does nothing, and frees its buffer. A type whose `drop` prints its element would read a dead local.

[10.16.2] **Which origins a drop uses.** Dropping a value of type `T` uses:

1. if `T` has a `Drop` impl, every origin in `T`: its own origin parameters and every origin in its arguments, except an argument for a plain parameter (10.16.3);
2. for each argument so excepted, the origins that dropping a value of that argument would use;
3. for each part of `T`, whether or not `T` has a `Drop` impl, the origins that dropping the part would use. Dropping a reference, a raw pointer, or a function value uses none;
4. if the type is not known where the drop is, every origin in it: a type parameter, an associated type, a computed type (5.5.1), or a `some(…)`.

So a struct with no `Drop` impl of its own, such as one that holds a `List(&str)`, uses only what its parts use.

[10.16.3] **Plain parameters.** A type parameter `T` of a type is plain when code that has a value of the type can only move a `T`, store it, and drop it. That is so when all of this holds, and in no other case:

- its bounds are only `Sized`, `Copy`, `Send`, `Sync`, `Bits`, and origin bounds;
- the declaration names `T`, or `Self`, nowhere else but in the types of its fields, so in no other bound and in no `where`;
- the types of its fields are made only of numbers, vectors, `bool`, `char`, `void`, `never`, `str`, type parameters, pointers, references, arrays, slices, tuples, and structs and unions whose own fields are. What the type is given for a parameter does not count.

This lists what is allowed, so whatever it does not name, a later feature included, makes `T` not plain. A program may then be refused for no reason, and the value dropped earlier with `discard`, but a borrow that has ended is never read. The type’s declaration decides it, and its author writes nothing for it:

```
struct Vec(T: type(Sized)) { ptr: *T, len: usize, cap: usize }

impl<T: type(Sized)> Drop for Vec(T) {
    fn drop(v: &mut Vec(T)) {
        for i in 0..v.len {
            _ := unsafe { ptr::read(ptr::offset(v.ptr, i)) };
        }
        unsafe { free_buffer(v.ptr as *mut T, v.cap) };
    }
}
```

So a `Vec(&i32)` may outlive the `i32`. A `Vec(Printer(&i32))`, where `Printer` has a `Drop` impl and a parameter that is not plain, may not, by rule 2. In `ListIn(T, A)`, `T` is plain and `A: type(Allocator)` is not, so a list never outlives its allocator.

[10.16.4] **Why it is enough.** Generic code may use only what its bounds provide (7.2.1), and looking at a type, or having it filled in, needs a bound as well (7.2.5, 7.2.7). A function that reads a `T` must ask for the bound that lets it, and `drop`, whose impl has the bounds of its type (10.5.4), cannot give what it does not have. So no body is examined, however many calls lie between. Another bound or a `where` that names `T` could give `drop` something that takes a `T`. A function value or an `any(…)` could have been made where `T` was known, and a computed type may turn out to be either. That is why none of these is on the list of 10.16.3. Unsafe code that hides a `T` behind a pointer that does not name it, such as a `*mut void`, must keep the borrows in the `T` valid itself, or bound the parameter with `Reflect`, which makes it not plain.

[10.16.7] **Trait objects.** Dropping an `any(…, 'o)` uses `'o`: the hidden type is unknown, so its destructor may observe everything the object’s origin allows.

### 10.17 Unions, optionals, raw unions, and `Bits`

Tagged unions stay the default and are fully safe, payload references included; `raw union` is the untagged form, whose field reads are safe exactly when every field’s type is `Bits`.

**Tagged unions and optionals**

[10.17.1] **Tagged unions.** `union` declares a tagged union with a `u32` tag. `union(u8)` chooses the tag type, an integer type that can hold every variant’s tag value (5.3.2). The tag is stored first, and each payload at the first offset after it that suits the payload’s alignment.

```
union(u8) Token {
    number: f64,
    ident: u32,
    eof,
}
```

[10.17.2] **Optionals.** `?T` is the tagged union `Option(T)`, stored without a tag when `T` has a value it never uses (5.7.3). Everything said of tagged unions here applies to it.

[10.17.3] **Payload references are allowed.** A pattern that matches by reference binds references into the active payload, and `&u.f` and `&mut u.f` borrow it as well. Changing the active variant writes the whole union, which conflicts with any live loan on a payload (10.11.5). The soundness hole that once forced payload references to be banned cannot occur.

[10.17.4] **Reading a payload.** Reading a field of a tagged union directly, `u.number`, is a by-value match on that variant that yields `?T`. For a non-`Copy` payload it moves the union; through a reference it is an error, and `&u.number` borrows the payload instead (9.7.3).

[10.17.5] **Dropping one** drops the active payload.

**Raw unions**

[10.17.6] **Declaration and layout.** `raw union` declares an untagged union. Every field starts at offset 0. The size is the largest field’s size rounded up to the largest field alignment. A raw union is FFI-safe when all its fields are (10.22.2).

```
raw union Word {
    bits: u32,
    float: f32,
    bytes: [u8; 4],
}

w := Word { float: 1.5 };
b := w.bits;
```

[10.17.7] **A raw union is never dropped.** Nothing says which field holds a value, so when a raw union’s owner goes away, or it is assigned over, nothing runs, and a value it holds leaks. A value that needs its `drop` is taken out first, which is usually the job of a struct that keeps its own tag beside the union. A raw union cannot implement `Drop`, and Hexlang needs no `ManuallyDrop`.

```
raw union Payload { text: String, number: f64 }

struct Value { is_text: bool, payload: Payload }

impl Drop for Value {
    fn drop(v: &mut Value) {
        if v.is_text {
            _ := unsafe { ptr::read(@raw_mut(v.payload.text)) };
        }
    }
}
```

[10.17.8] **Construction.** A raw union literal names exactly one field. That field is written, and every other byte of the union is set to zero. So a raw union whose fields are all `Bits` never holds an uninitialized byte. The optimizer removes the fill wherever every byte is written afterwards. Code that must avoid it, such as hot paths building large raw unions, builds the value as `Uninit(U)`, writes its bytes through `@raw_mut`, and calls `assume_init`, which requires the bytes to be a valid `U` (10.21.10, 10.21.11). A raw union declared without a value must be assigned a whole one before a field of it can be written (9.2.7).

[10.17.9] **`Bits`.** A type is `Bits` when it has no padding and every bit pattern of its size is a valid, initialized value. Integer and floating-point types are, vectors of numbers (5.9.3), and arrays, tuples, and anonymous structs made only of `Bits` types and laid out with no padding (5.3.7). A named struct, packed struct, raw union, or open union (5.3.8) is `Bits` only through an empty impl, `impl Bits for Color {}`, which the compiler checks:

- every field is `Bits`, or for a packed struct, as 5.8.5 says, and the tag type of an open union is `Bits`;
- a struct has no padding, and in a raw union at least one field is as large as the union;
- the type has no `Drop` impl;
- the impl of a generic type holds for all the arguments its bounds allow, as when every field has the same type parameter, bounded by `Bits`, for its type.

The impl is needed because safe code can make a `Bits` type from any bytes, without the functions that keep its private fields right. `bool`, `char`, `void`, references, other tagged unions, and raw pointers are never `Bits` (a pointer made from arbitrary bits has no provenance, 10.21.9).

[10.17.10] **Field access.**

| Operation | Safe when | Otherwise |
| --- | --- | --- |
| Reading `u.f` | every field of the union is `Bits` | requires `unsafe`: the bytes must be a valid `f` (10.21.10) |
| Writing `u.f = v` | always |  |
| `&u.f`, `&mut u.f` | every field of the union is `Bits` | requires `unsafe` |
| Moving out a non-`Copy` field | never | `unsafe { u.f }` moves those bytes out as `f`’s type and consumes the union |

Writing is always safe: overwriting bytes cannot create an invalid value of the field written, and at worst it leaks what was there. A field whose type is a type parameter counts as `Bits` only when the parameter is bounded by it.

[10.17.11] **No tag.** A raw union cannot be matched, has no field tests, and is not accepted by `@tag`, `@tagname`, or `@destruct`. Code that needs to know the active field keeps its own tag beside the union.

[10.17.12] **Borrowing.** Every field of a raw union overlaps every other (10.11.5), so borrowing any field borrows the whole union.

[10.17.13] **`Copy` for raw unions.** A raw union may implement `Copy` when all its fields are `Copy`, as any named type may.

[10.17.14] **Reflection.** A raw union is described by a `union_type` whose `kind` says it is raw, with its fields and no tag type. A tagged union’s description gives its tag type (7.8.5).

**Bitcasts**

[10.17.15] **`bitcast(T, x)`** reinterprets the bytes of `x` as a `T` of the same size. The two sizes must be known to be equal where it is written, in `unsafe` code as well, and otherwise it is an error. So in generic code, both are the same for every argument, as those of `*T` and `*mut T` are, and those of `T` and `[u8; sizeof(T)]`, or the parameters are filled in (7.2.5). It is safe when both types are `Bits`, and requires `unsafe` otherwise, where the bytes must form a valid `T`.

### 10.18 Static data and constants

Static data lives for the whole program and is never freed. It can be mutated only through types that are safe to share between threads, and borrowing it gives origin `'static`.

[10.18.1] **Statics.** A `static` item names one location that exists for the whole program. Its initializer is evaluated at compile time. It is never moved from and never dropped.

[10.18.2] **Mutation only through `Sync` interior mutability.** A static can be read and shared-borrowed, never assigned or mutably borrowed. Its type is `Sync`, as that of all static data is (10.18.8). So a static is mutable only through a type built for shared mutation, such as an atomic or a mutex; an `UnsafeCell` alone is not `Sync`. There is no `static mut`. Global state that the program synchronizes itself is kept in a `SyncUnsafeCell` (10.19.8).

[10.18.3] **Origins.** A reference to a static, or into one, has origin `'static`. Borrowing a static creates no loan, since nothing can invalidate it.

[10.18.4] **Promotion.** `&e` of a constant expression is promoted to anonymous static data under 10.2.7, giving `&'static T`.

[10.18.5] **Constants.** A `const` names a value computed once at compile time. Each use is a fresh copy of it, as if the value were written there, whatever its type, and is owned and dropped as any other value is. So `&NAME` borrows a temporary, or static data where 10.2.7 promotes it, and two uses of a constant `Cell` are two cells. A value that owns a heap block cannot be a constant, since the block has ended by then (10.15.9). `freeze` keeps it, and gives a reference:

```
const NONE_YET: List(u32) = List::new();
const PRIMES: &'static [u32] = primes_below(1000).freeze();
```

[10.18.6] **String literals** are static data of type `&'static str`.

[10.18.7] **Keeping a block.** `unsafe fn ptr::make_static<T: type>(p: *mut T)` makes the heap block that `p` points into static data. It copies nothing, and does not follow pointers held in the block.

- At compile time, the block becomes part of the program, placed as a static of type `T` is: in writable memory when `T` contains an `UnsafeCell`, and in read-only memory otherwise. Compile-time code that later writes to it or frees it is an error.
- At run time, the call does nothing. Neither does it for a pointer to no block, such as that of an empty buffer.
- The caller promises that the block is never freed or resized, and is used from then on only as a static of type `T` may be.

A container offers this as a safe `freeze`, since its author knows which blocks it owns. For the `Vec` of 10.16.3:

```
impl<T: type(Sync, 'static)> Vec(T) {
    pub fn freeze(v: Vec(T)): &'static [T] {
        .{ ptr: data, len, .. } := @destruct(v);
        return unsafe {
            ptr::make_static(data as *mut T);
            &*ptr::slice(data, len)
        };
    }
}
```

[10.18.8] **All static data is `Sync`,** since every thread can reach it, however it was made: a static, a promoted value (10.2.7), a block kept by `ptr::make_static` (10.18.7), or the value of an attribute (4.6.9). Only a `#[thread_local]` static need not be, since each thread has its own (10.24.7).

[10.18.9] **Statics at compile time.** Compile-time code may refer to a static and read one. Reading or writing one whose type contains an `UnsafeCell` is an error, since what it holds would depend on the order in which the compiler works. So compile-time code depends on its inputs alone, and a constant copied into each use (10.18.5) is what computing it again there would give.

### 10.19 Interior mutability and shared ownership

Mutation through a shared reference goes through exactly one primitive, `UnsafeCell`; everything else, from `Cell` to reference counting, is library code built on it.

[10.19.1] **`UnsafeCell(T)`** is the only way to mutate data reachable through a shared reference. `core::cell::UnsafeCell::get(c: &UnsafeCell(T)): *mut T` returns a raw pointer to the contents; writing through it is allowed even while shared references to the cell exist, subject to the aliasing rules for the pointer (10.21.13). `get_mut(c: &mut UnsafeCell(T)): &mut T` needs no promise, since nothing else reaches the contents while the cell is borrowed `&mut`. The optimizer never assumes that memory inside an `UnsafeCell` is unchanged while a shared reference to it is live. `UnsafeCell(T)` is invariant in `T`, not `Sync`, and has the same layout as `T`.

[10.19.2] **Library types on top**, all in `base::cell` (section 11.12):

| Type | Checking | Failure |
| --- | --- | --- |
| `Cell(T)` | none needed: values are copied in and out, never borrowed | none |
| `RefCell(T)` | a runtime borrow count | `borrow`/`borrow_mut` panic on conflict; `try_borrow`/`try_borrow_mut` give an optional |
| `OnceCell(T)` | written at most once | `set` returns the value back if already set |

None of them is `Sync`. Thread-safe counterparts are in section 10.24.

[10.19.3] **`RefCell` guards.** `borrow` returns a guard holding a shared reference whose origin includes the cell; the guard’s `Drop` decrements the count. Leaking a guard leaves the cell borrowed forever, which is safe: later `borrow_mut` calls panic, and `try_borrow_mut` gives `.none`.

[10.19.4] **Reference counting.** `Rc(T)` is a library type in `base` built on raw allocation and `Cell`; `Weak(T)` is its non-owning counterpart. Cloning an `Rc` increments the count; dropping it decrements the count and, at zero, drops the `T` and frees the allocation. `Rc::into_inner(r: Rc(T)): ?T` gives the value when `r` was the last handle, and `.none` otherwise. `Rc::from_own` moves a value in a `*own`, a trait object included, into a counted block.

[10.19.6] **Cycles leak.** A cycle of `Rc` handles is never freed, and anything it holds leaks. That is safe (10.6.1), and it is why no unsafe code may rely on a destructor running. `Weak` breaks cycles where the program needs them freed.

[10.19.7] **Interior mutability and the borrow checker.** The borrow checker treats `&RefCell(T)` and the other types like any shared reference. The exclusivity they provide at runtime is library logic built on `UnsafeCell` and raw pointers, sound because each type upholds 10.21.13 internally.

[10.19.8] **`SyncUnsafeCell(T)`**, in `base::cell`, is an `UnsafeCell(T)` that is `Sync` when `T` is. It is for a static that the program synchronizes itself, as code with one thread and interrupt handlers does. Each access is `unsafe`, and must not race with another (10.24.2):

```
static TICKS: SyncUnsafeCell(u32) = SyncUnsafeCell::new(0);

fn tick() {
    unsafe { *TICKS.get() += 1 };
}
```

### 10.20 Allocation

Heap memory comes from allocators. `*own T` is the language’s one owning pointer, containers carry the allocator they use, and running out of memory is a returned value, with trapping wrappers for convenience.

[10.20.1] **`Layout`.** `core::Layout` holds the size and the alignment of a block of memory. `Layout::new(size, align)` and `Layout::array<T>(n)` give a `Layout!LayoutError`, whose error says what is wrong: `bad_align` when the alignment is not a power of two, `empty` when the size is 0, and `too_large` when the size rounded up to the alignment is more than `isize::MAX`. So every `Layout` is one that an allocator can be asked for. What takes no memory has no block: `layout(T)` is then `.none` (7.7.19), and its address is `ptr::dangling()`. `Layout` is the only layout type: a tagged union’s tag offset comes from `@tagoffset(T)` (7.7.32).

[10.20.3] **The `Allocator` trait.**

```
pub unsafe trait Allocator {
    fn alloc(a: &Self, layout: Layout): ?*mut u8;
    unsafe fn free(a: &Self, block: *mut u8, layout: Layout);
    unsafe fn resize(a: &Self, block: *mut u8, from: Layout, to: Layout): ?*mut u8;
}
```

- It is an `unsafe trait` (10.21.3): an impl promises that every block it returns is valid for its layout, aligned, and disjoint from every other live block, until it is freed, even if the allocator is moved. `.none` means that there is no memory. A block is otherwise a plain raw pointer, and nothing frees it but the code that asked for it.
- `free` and `resize` are `unsafe` because `block` must have come from this allocator with that layout. `resize` grows or shrinks a block, in place or by moving it, keeping its contents up to the smaller size; `to` must have the block’s alignment, and on `.none` the original block is still valid. These three operations are the whole interface: zeroed allocation, alignment changes, and other conveniences are built on top of them by callers.
- `alloc` must honour any alignment a `Layout` can hold, or give `.none`. A `Layout` is never empty (10.20.1), so no allocator has to think of a size of zero.

[10.20.4] **`Global`** is a zero-sized type implementing `Allocator`. It passes every request on to the program’s global allocator, a static that a package declares as `#[global_allocator] static ALLOC: MyAllocator = …;`, whose type must implement `Allocator` and `Sync`. `std` declares one, and another package may replace it (14.5.2). A program that uses `Global` at run time and has no global allocator is an error. The global allocator itself must not allocate through `Global`.

[10.20.11] **Nothing depends on which allocator it is.** Code may rely only on what `Allocator` promises of `Global`, and that holds for `unsafe` code too: not on the allocator’s type, on how it places blocks, or on what else it does. A package that declares a global allocator cannot rely on it either, since a package that uses it may declare another. Code that needs a certain allocator uses a value of that type itself, such as a static of its own given to `ListIn::new_in`.

[10.20.7] **`*own T`** is a built-in type: a pointer to a `T` in a heap block of its own, owning both. The block came from `Global` with the layout of the value in it, and nothing else owns it; a value of size zero has no block. It is one pointer wide, or as wide as a reference to `T` when `T` is unsized, is never null, and has no origin.

- `alloc(v)` makes one, and traps with code 5 when there is no memory. `ptr::try_alloc(v): *own T!T` gives `v` back instead.
- `*p` is a place of its own, under the same rules as a field of `p`: it is read, written, and borrowed safely, its fields are disjoint, and a value that moves may be moved out of it (10.4.2). Field accesses and method calls look through it (9.7.2).
- It moves. Dropping one drops the value and frees the block, so nothing else has to, and `discard(p)` does it early.
- `*own Circle` coerces to `*own any(Draw)`, and `*own [T; N]` to `*own [T]` (9.6.6). A `*own` of a closure is called as the closure is (10.14.4).
- `ptr::into_raw(p): *mut T` gives up ownership for a plain pointer, which a foreign library can keep. The block can then be owned again, or freed through `Global`. `unsafe fn ptr::from_raw(p: *mut T): *own T` makes a `*own` of a pointer. The caller promises that `p` is the start of a live block from `Global` with the layout of the value it points at, that the value is valid, and that nothing else owns the block. From then on this `*own` alone frees it, so no second one is made of the same pointer. For a value of size zero, `p` is any aligned pointer. A `&mut T` becomes a `*mut T` by coercion, so `from_raw(&mut x)` compiles in an `unsafe` block, and breaks the promise for a local `x`.
- `ptr::freeze(p: *own T): &'static T`, where `T: type(Sync, 'static)`, keeps the block for good, at compile time as well (10.18.7).
- It is `Send` and `Sync` when `T` is. It counts as a raw pointer in the aliasing model, so moving one ends no other pointer’s permissions.

An owning pointer into any other allocator is a library type built on raw pointers.

[10.20.5] **Containers carry their allocator.** An allocating container is generic over its allocator and stores it: `ListIn(T, A)` and `MapIn(K, V, S, A)`. `base` names the usual forms with aliases, `const List(T: type): type = ListIn(T, Global);` and `const Map(K: type, V: type): type = MapIn(K, V, DefaultHasher, Global);`. A stored `Global` takes no space. What is said of `List(T)` and `Map(K, V)` holds with any allocator unless it says otherwise, and an impl for them is headed by `ListIn(T, A)` or `MapIn(K, V, S, A)`, since `Global` is not a parameter (6.2.2). A constructor that takes no allocator, such as `List::new()`, needs `A: type(Default)` and uses `A::default()`, which `Global` has; `ListIn::new_in(a)` takes the allocator to use.

[10.20.6] **Failure is a value.** Every allocating operation has a fallible form that reports failure and gives back whatever it was handed, as `List::try_push(l: &mut List(T), v: T): void!T` does. What has nothing to give back fails with an `AllocError`, a type of `core` that says only that there was no memory. The convenient forms, `alloc` and `List::push`, are thin wrappers that trap with code 5. Code that must survive running out of memory, as a kernel must, uses the fallible forms.

[10.20.8] **Arenas** are library types. An arena hands out references with the arena’s origin, `fn alloc(a: &Arena, v: T): &mut 'a T`, and frees everything at once when it is dropped, without running the values’ destructors. That is a leak of those values, which is safe.

[10.20.9] **Comptime.** During comptime evaluation, `Global` allocates from the compiler’s comptime heap, whose blocks end with the evaluation (10.15.9).

[10.20.10] **Sharing an allocator.** `core` implements `Allocator` for `&A` wherever `A: type(Allocator)`, so many containers can share one allocator by storing a reference to it, as in `ListIn(T, &'a Arena)`. The borrow checker ensures the allocator outlives every container that uses it, and sharing it across threads requires `A: type(Sync)` (10.24.1). No `unsafe` is needed where it is used; only the allocator’s own implementation is unsafe code. Passing the allocator to every call instead, as Zig’s unmanaged containers do, cannot be made safe, because nothing ties a buffer to the allocator that made it, so `base` offers such containers only through `unsafe` methods.

### 10.21 Unsafe code, raw pointers, and the abstract machine

`unsafe` marks the operations whose safety the compiler cannot check; the abstract machine defined here says exactly what those operations may do, and anything outside it is undefined behaviour.

**Unsafe code**

[10.21.1] **`unsafe` blocks and functions.** An operation listed in 10.21.2 is allowed only inside an `unsafe { … }` block. An `unsafe fn` may be called only inside one. The body of an `unsafe fn` is not itself an `unsafe` block: unsafe operations inside it still need one, so every unsafe operation is marked where it happens.

[10.21.2] **What `unsafe` permits.** Exactly these, and nothing else:

- dereferencing a raw pointer: reading, writing, or creating a reference from `*p`;
- calling an `unsafe fn`, including every foreign function (10.22.1), any value of an `extern "C" fn` type (10.22.17), and the unchecked operations (10.21.14), and using a foreign variable (10.22.15);
- reading or borrowing a raw union field where 10.17.10 does not make that safe, or moving it out;
- `bitcast` between types that are not both `Bits` (10.17.15);
- implementing an `unsafe trait` (10.21.3);
- assembly (section 14.8);
- an attribute written `#[unsafe(…)]`, which stands outside any block (4.6.20, 4.6.21).

`unsafe` does not bypass privacy, the borrow checker, or move checking. Code inside it is checked exactly like other code; only these operations are added.

[10.21.3] **Unsafe traits.** `unsafe trait T { … }` declares a trait whose implementations promise something the compiler cannot check; implementing it requires `unsafe impl`. `Send`, `Sync`, and `Allocator` are unsafe traits.

[10.21.4] **Contracts.** Every `unsafe fn` and `unsafe trait` states its safety contract in its documentation, under the heading `# Safety`. Callers inside `unsafe` uphold it, and a comment above the block that begins with `SAFETY:` says how. A function that traps says when, under `# Traps`. The compiler checks none of this; the packages that come with it all do so.

**Raw pointers**

[10.21.5] **Raw pointer types.** `*T` and `*mut T` are never null, but may dangle or be unaligned, and carry no origin and no loans. A pointer that may be null is `?*T` or `?*mut T`, which is the size of the pointer (5.7.3), so Hexlang needs no `NonNull` type. References coerce to raw pointers as 9.6.5 lists. `@raw(p)` and `@raw_mut(p)` create raw pointers to a place without creating a reference first, which matters for unaligned or uninitialized places. They access no memory, so they are safe even for a place reached through a raw pointer, as `@raw((*p).x)` is; its address wraps around, and one that would come out as 0 is that of `dangling()` instead. `core::ptr::dangling()` gives an aligned, non-null pointer for zero-sized types and empty buffers.

[10.21.6] **Operations.** Comparing, copying, and casting pointers are safe, and so is `wrapping_offset(p, n)`, which moves a pointer by `n` elements to any address but 0 and gives a `?*T`, `.none` for that one; only accessing memory through the result needs it to be in bounds. `slice(p: *T, n: usize): *[T]` and `slice_mut(p: *mut T, n: usize): *mut [T]` make a pointer to `n` elements, and are safe for the same reason. These `core::ptr` functions are `unsafe`:

| Function | Requirement beyond 10.21.10 |
| --- | --- |
| `offset(p: *T, n)`, and `offset_mut(p: *mut T, n)`, which gives a `*mut T` | the result stays within the same allocation, or one past its end |
| `read(p)`, `write(p, v)` | `p` aligned for `T` |
| `read_unaligned(p)`, `write_unaligned(p, v)` | none |
| `read_volatile(p)`, `write_volatile(p, v)` | `p` aligned; see 10.21.12 |
| `copy(src, dst, n)` | both ranges valid; they may overlap |
| `copy_nonoverlapping(src, dst, n)` | both ranges valid and disjoint |

[10.21.7] **References from raw pointers.** `&*p` or `&mut *p` creates a reference whose origin is inferred from its uses (10.11.15). The `unsafe` code guarantees that, for as long as the reference is used, the pointee is a valid `T` and the reference’s aliasing guarantees (10.21.13) hold.

**The abstract machine**

[10.21.8] **Memory.** Memory consists of allocations: the storage of a local, a heap block, or a static. Foreign code, assembly, and the platform may provide memory as well: what `malloc` returns, a page mapped by the system, or a region the linker names. It is an allocation from when it is handed over until it is taken back, and a pointer they give for it has its provenance (10.21.9). No allocation includes address 0. Each has an address, a size, an alignment, and is live or dead. Each byte of an allocation is either uninitialized, or initialized with a `u8` value and possibly a fragment of a pointer’s provenance.

[10.21.9] **Provenance.** Every pointer value, raw or reference, carries provenance: which allocation it may access, and its tag in the aliasing model (10.21.13).

- Accessing memory through a pointer requires the address to lie inside the provenance’s allocation, and that allocation to be live.
- Pointer arithmetic keeps provenance.
- Casting a pointer to an integer exposes its provenance. `ptr_from_addr(a: usize): ?*T` produces `.none` for address 0, and otherwise a pointer whose provenance is that of a previously exposed allocation containing `a`, if there is one. This is the PNVI-ae-udi model proposed for C.
- A pointer assembled from bytes that are not a whole pointer’s bytes, in order, has no provenance.

[10.21.10] **Validity invariants.** A value produced at a type, by reading it at that type, passing it, returning it, or assigning it, must satisfy:

| Type | Valid when |
| --- | --- |
| integers, floats | every byte initialized; in an integer whose width is not 8, 16, 32, or 64 bits, the bits beyond the width are as 5.1.11 says |
| `bool` | one byte, 0 or 1 |
| `char` | a Unicode scalar value |
| pattern type | a value of its set (5.10.6) |
| tagged union | a valid tag, and a valid payload for it |
| `&T`, `&mut T` | non-null, aligned, pointing to a live allocation holding a valid `T` (for a wide pointer, valid metadata) |
| raw pointers | every byte initialized; any address except 0 |
| function types | non-null, pointing to a function of that signature |
| `any(…)` | a valid data pointer and vtables for the hidden type |
| struct, tuple, array | every field and element valid; padding may be anything |
| raw union | every byte initialized when every field is `Bits`, so that safe reads (10.17.10) never see uninitialized memory; otherwise, always |
| `Uninit(T)` | none |

[10.21.11] **`Uninit(T)`** has the layout of `T`, and its bytes may be uninitialized. Writing it is safe; `unsafe fn assume_init(u: Uninit(T)): T` requires that it holds a valid `T`. Dropping one drops nothing. Buffers that are filled before use are `[Uninit(T); N]` or raw memory from an allocator.

[10.21.12] **Volatile access and devices.** Volatile reads and writes are never removed, duplicated, or reordered relative to each other. Volatile access to an address outside every allocation, such as a memory-mapped device register obtained with `ptr_from_addr`, is defined when the target platform documents that address. Ordinary accesses to such addresses are undefined behaviour. Device memory at address 0, which no pointer can hold, is reached through assembly (14.8).

[10.21.16] **Devices that use memory.** A device that reads or writes memory by itself, as by DMA, is another thread (10.24.2), which may use every allocation whose address was exposed and given to it (10.21.9). The driver orders its accesses. A fence followed by the volatile write that starts the device puts everything before them ahead of the device’s work. A volatile read that finds the work done, followed by a fence, puts that work ahead of everything after them. Where the device does not see the processor’s caches, the driver flushes them as well.

[10.21.13] **Aliasing model.** Hexlang’s aliasing model is Tree Borrows as published at PLDI 2025 by Villani, Hostert, Dreyer, and Jung, with the adaptations below. It defines what code may do through references and the raw pointers derived from them. Its guarantees, which the optimizer relies on:

- While a `&mut T` is in use, no access to its pointee happens except through it or through pointers derived from it.
- While a `&T` is in use, its pointee does not change, except for bytes inside an `UnsafeCell`.
- A reference passed as a function argument stays valid in that sense until the function returns, even if the function stops using it.
- A raw pointer derived from a reference has that reference’s permissions and loses them when the reference’s permissions end.

The rules are the published model’s. Each reference gets a tag in its allocation’s tree, as a child of the pointer it was derived from, and a raw pointer uses the tag of the reference it came from. A `&mut` starts reserved and becomes active on its first write; a `&` is frozen, except for bytes inside an `UnsafeCell`; a reference argument is protected until its function returns. Hexlang adapts the model in three ways:

1. A parameter with a field list creates tags only for the bytes of the listed fields (section 10.12).
2. There are no exceptions for pinned or self-referential data, which the language does not have.
3. Raw unions and `Uninit(T)` follow the general rules for bytes, with no exceptions.

**Changes to the model.** Removing undefined behaviour from the model may happen in any release, since no correct program breaks. Adding undefined behaviour happens only in a new edition, with a migration lint. The conformance suite holds programs the model must accept and programs that violate it, which keeps this text and the optimizer in agreement. The complete rule text is a chapter of its own, written from the published model with these adaptations.

[10.21.14] **Unchecked operations** are `unsafe fn`s: `unchecked_add`, `unchecked_sub`, `unchecked_mul`, `unchecked_shl` and the others (overflow is undefined behaviour), `get_unchecked` and `get_unchecked_mut` (an out-of-range index is undefined behaviour), `unreachable()` (reaching it is undefined behaviour), and `assume(c)` (`c` false is undefined behaviour).

[10.21.15] **Undefined behaviour.** The complete list:

1. accessing memory outside the provenance’s allocation, or in a dead allocation;
2. a misaligned access where alignment is required (10.21.6, 10.21.10);
3. reading uninitialized bytes at any type other than `Uninit(T)`, a raw union’s unread bytes, or padding;
4. producing a value that breaks its validity invariant (10.21.10);
5. violating the aliasing model (10.21.13);
6. a data race (10.24.2);
7. calling a function through a pointer of the wrong type;
8. violating the contract of an `unsafe fn` or an `unsafe trait`;
9. writing to a static other than through `UnsafeCell`, or to promoted or constant data;
10. reaching a condition 10.21.14 declares undefined;
11. a volatile or ordinary access to device memory outside 10.21.12;
12. running a function compiled with a processor feature on a processor without it (14.1.4);
13. breaking an obligation of assembly (14.8.5, 14.8.7).

Safe code cannot cause any of these (10.1.2).

### 10.22 Foreign functions

Foreign code cannot keep any of Hexlang’s promises, so every call across the boundary is `unsafe`, and only FFI-safe types may cross it.

[10.22.1] **Declarations.** A block `extern "C" { … }` declares functions and variables implemented outside Hexlang, each under its linker symbol. A declared function may have origin parameters but no others. Calling one is always `unsafe` (10.21.2), and no declaration can say otherwise: a function that is safe for every argument gets a safe Hexlang function around it. Each `unsafe` use of a declared item promises that its declaration matches what the library defines. An `extern "C" fn` outside such a block needs a body, and defines a Hexlang function callable from C.

[10.22.2] **FFI-safe types.** Integer types of 8, 16, 32, and 64 bits, `isize`, `usize`, floating-point types, `bool`, `char` as a `u32`, pattern types on any of these, raw pointers to sized and foreign types and to `void` (`*T` where the foreign side never uses null, `?*T` and `?*mut T` where it may), references to sized and foreign types (passed as pointers), `?&T` and `?&mut T`, function types declared `extern "C"` and `?` of one, with `.none` as a null pointer in each, `#[repr(C)]` structs whose fields are FFI-safe, `#[repr(C)]` all-void unions, packed structs (as their backing integer), and raw unions whose fields are FFI-safe. An array of FFI-safe elements is FFI-safe as a field or behind a pointer, but not as a parameter or a result, and a result may also be `void` or `never`. Other tagged unions, results and other optionals among them, slices, `str`, trait objects, closures, and `*own T` are not FFI-safe. A foreign signature using a type that is not FFI-safe is an error.

[10.22.3] **References in foreign signatures.** A reference parameter is passed as a pointer. The `unsafe` call promises that the foreign code does not keep it past the reference’s origin, does not write through a shared reference, and respects the aliasing model (10.21.13). A reference returned from a foreign function gets an origin from the signature as usual, and the caller vouches for it.

[10.22.4] **Ownership across the boundary.** Ownership never crosses implicitly. Memory allocated by foreign code is freed by foreign code, and memory Hexlang allocated is freed by Hexlang, unless a library documents otherwise and its `unsafe` wrapper upholds that.

[10.22.7] **Unwinding.** Hexlang never unwinds (section 10.23). A foreign function that unwinds into Hexlang frames, such as a C++ exception passing through, is undefined behaviour. So are a `longjmp` over a Hexlang frame, and a call from Hexlang of a function that can return twice, as `setjmp` does. A trap in Hexlang code that foreign code called ends the whole process, and foreign code cannot catch it, so a function meant for C reports an expected failure through its result.

[10.22.8] **Callbacks.** A callback given to C is an `extern "C" fn` or a closure with no captures (10.14.9). A closure with captures is passed as two arguments, a pointer to it and a generic `extern "C" fn` that calls it, where the foreign function hands the pointer back on each call:

```
unsafe extern "C" fn trampoline<F: type(Call(struct { c::int }))>(user: ?*void, code: c::int) {
    f := user catch @panic("`run_events` always passes a pointer");
    f := unsafe { &*(f as *F) };
    f(code);
}

fn run_events<F: type(Call(struct { c::int }))>(on_event: F) {
    unsafe { lib_run_events(trampoline<F>, &on_event) };
}
```

The `unsafe` call that hands the callback over promises that it is called with valid arguments, on a thread where that is allowed, and only while the closure lives.

[10.22.9] **Foreign types.** `extern struct Name;` declares a type whose contents only foreign code knows. It takes no parameters and has no fields. It is unsized (5.2.13), but a reference or raw pointer to it is one plain pointer, with no length beside it, and is FFI-safe. A `*own` of one is an error, since neither its size nor how to drop it is known. Each foreign type is a type of its own, so a pointer to one is never taken for a pointer to another. It may have impls, but the compiler implements nothing for it, `Send` and `Sync` included. A shared reference to one says nothing about whether its contents change.

[10.22.10] **C strings.** `core::c::CStr` is a foreign type (10.22.9) that is `Send` and `Sync` and stands for text that ends at its first zero byte, so `&CStr` is C’s `const char *` and `?&CStr` one that may be null. A literal `c"…"` makes one (2.3.11), and so does `core::c::str(s)` from a compile-time `&str`, where a zero byte in `s` is a compile error. `CStr::bytes(s: &CStr): &[u8]` finds the length by looking for the zero byte, which it leaves out. A reference made from a foreign pointer, `unsafe { &*p }`, promises that the zero byte is there and that nothing changes the text while the reference lives.

[10.22.11] **C’s integer types.** `core::c` declares `char`, `schar`, `uchar`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `longlong`, and `ulonglong` as constants, each equal to the integer type C gives that name on the target: `c::long` is `i64` on 64-bit Linux and `i32` on Windows, and `c::char` is `i8` or `u8`.

[10.22.12] **Headers.** The compiler never reads C headers. Bindings are ordinary Hexlang source, which `hexc bindgen` writes from a header and a project keeps with its other files. It makes every C enum an open union (5.3.8), a second name for one enum value a constant, and every pointer one that may be null, since a header does not say which may.

[10.22.13] **Libraries.** `#[link("name")]` on an `extern "C"` block says that the library `name` supplies its items, and links the program with it when the program uses any of them. A block without one is supplied by whatever else the program is linked with. The manifest may say what a library is called on one operating system (4.1.8), so the source stays the same on all of them. A symbol that nothing supplies is an error when the program is linked, or keeps it from starting when the library is a shared one.

[10.22.14] **Loading at run time.** A function that may be missing is looked up by name while the program runs, as `vkGetDeviceProcAddr` does, and `bitcast` gives the pointer found its type. A library fills a whole struct of function pointers this way, taking the names from the struct’s fields, where a field of type `?extern "C" fn(…)` is a function that may be missing:

```
pub struct DeviceFns {
    pub vkCmdDraw: extern "C" fn(VkCommandBuffer, u32, u32, u32, u32),
    pub vkCmdBeginRendering: ?extern "C" fn(VkCommandBuffer, *VkRenderingInfo),
}

pub unsafe fn load<T: type(Reflect)>(device: VkDevice): T!&'static str {
    mut fns: T;
    comptime for f in (@typeinfo(T).struct_type catch @panic("this takes a struct")).fields {
        found := unsafe { vkGetDeviceProcAddr(device, core::c::str(f.name)) };
        comptime match @typeinfo(f.ty) {
            .{ optional_type: _ } => {
                @field(fns, f.name) = unsafe { bitcast(f.ty, found) };
            }
            _ => {
                @field(fns, f.name) = unsafe { bitcast(?f.ty, found) } catch return .{ err: f.name };
            }
        }
    }
    return fns;
}
```

[10.22.15] **Foreign variables.** `static name: T;` in an `extern "C"` block declares a variable of a foreign library, whose type must be FFI-safe but need not be `Sync`. It is a mutable place. Reading, writing, or borrowing it is `unsafe`, since foreign code may use it at any time. `@raw(name)` and `@raw_mut(name)` only take its address and are safe.

[10.22.16] **Variadic functions.** A declaration in an `extern "C"` block may end its parameters with `...`, as `fn printf(format: &CStr, ...): c::int;` does. The arguments given for it must be integers, floats, `bool`, or pointers that are FFI-safe, and are widened as C does: an integer narrower than `c::int`, or a `bool`, to `c::int`, and `f32` to `f64`. A number literal is an `i32` or an `f64`. The `unsafe` call promises that they are what the function expects. Such a function can only be called, never used as a value, and no Hexlang function is variadic.

[10.22.17] **C function pointers.** Calling a value of an `extern "C" fn` type is `unsafe`, wherever it came from, since nothing tells a pointer that foreign code gave from one to a Hexlang function. Such types do not implement `Call`, `CallMut`, or `CallOnce`, whose calls are safe; a closure around the call is passed instead. Calling a Hexlang `extern "C" fn` by its name is an ordinary call, and is safe unless it is declared `unsafe`.

[10.22.18] **Libraries for C.** `hexc build --shared` and `hexc build --static` make a library that C can link, and a C header beside it. The library exposes exactly the package’s `extern "C"` functions and the statics that have an `export_name` (4.6.21), and the header declares them with the types their signatures use. A type that is not FFI-safe may appear there only behind a pointer, and the header declares it without its contents. A library needs no call to start it, since its statics are computed at compile time. It has no `main`, and no start function runs in it (14.5.6).

### 10.23 Traps and the memory model

A trap ends the program at once: nothing unwinds, no destructor or deferred statement runs, and recovery happens only outside the program. In a shader, it ends the thread (14.9.23).

[10.23.1] **No unwinding.** A trap never unwinds the stack. No `Drop`, `defer`, or `errdefer` runs after it, and no code observes a half-finished state. There is no panic safety to reason about and no way to catch a trap.

[10.23.2] **Errors and traps.** A failure a caller can handle is an error value, returned as a `T!E` or a `?T` and handled with `try`, `catch`, or `match` (section 9.13). A trap is a failure no caller handles. A trapping function is best written as a thin wrapper over a fallible one, so code that must not stop has a form to call (10.20.6).

[10.23.3] **Where memory goes.** Natively, the operating system reclaims a trapped process’s memory and handles; on a microcontroller, the configurable trap handler logs and resets, and never returns.

[10.23.6] **Two failures outside the trap model.** Running out of stack aborts (14.6.3), like a power failure: it is an environment failure, not a program trap, and nothing runs after it. Allocation failure is never a trap by itself; only the trapping wrappers of 10.20.6 turn it into one.

### 10.24 Threads

Safe code cannot race: `&mut` is exclusive, sharing across threads requires `Sync`, and moving requires `Send`.

[10.24.1] **`Send` and `Sync`.** `Send` means a value may be moved to another thread. `Sync` means a value may be shared between threads by reference: `T: type(Sync)` exactly when `&T: type(Send)`. Both are unsafe traits (10.21.3) that the compiler implements automatically:

- a struct, tuple, array, tagged union, raw union, or closure is `Send` when all its fields or captures are, and `Sync` when all are;
- `&T` is `Send` when `T` is `Sync`; `&mut T` is `Send` when `T` is `Send`; both are `Sync` when `T` is;
- raw pointers are neither, so a type holding one opts in with `unsafe impl`;
- numbers, `bool`, `char`, `str`, and function types are both, and an `any(…)` is each only when its traits list or require it;
- `UnsafeCell(T)` is `Send` when `T` is, and never `Sync`; so are `Cell`, `RefCell`, and `OnceCell`;
- `Rc(T)` is neither.

A type that must not be `Send` or `Sync` despite its fields holds the zero-sized marker `core::marker::NotSend` or `core::marker::NotSync`. There are no negative impls.

[10.24.2] **Data races.** A data race is two accesses to the same memory location from different threads, at least one a write and at least one not atomic, not ordered by happens-before. A data race is undefined behaviour (10.21.15). Safe code cannot cause one: mutation needs `&mut`, which is exclusive, or interior mutability, which is `Sync` only when it synchronizes.

[10.24.8] **What orders threads.** Happens-before is that of the C++20 memory model. Besides atomics and fences (10.24.5), these create it:

- what a thread does before it spawns another comes before all that the new thread does;
- all that a thread does comes before a join of it returns;
- what is done before a lock is released comes before what the next holder does;
- what is done before a value is sent on a channel comes before what is done after it is received;
- what `Once` runs comes before any call that finds it done returns.

[10.24.3] **Spawning.** `thread::spawn(f)` requires `f: type(CallOnce(struct {}), Send, 'static)` with a `Send` and `'static` result. It returns a `JoinHandle(T)`: `join(h): T` waits for the thread and gives its result, and dropping the handle detaches the thread, since a drop that waited could wait forever.

[10.24.4] **Scoped threads** may borrow the caller’s locals, since the scope joins every thread before it returns. So the guarantee comes from the extent of a call, not from any destructor (10.6.1):

```
pub fn scope<'env, F: type(move fn(s: &Scope('env)): R), R>(f: F): R { … }

impl<'env> Scope('env) {
    pub fn spawn<F: type(move fn(): T, Send, 'env), T: type(Send, 'env)>(s: &Self, f: F): ScopedHandle(T, 'env) { … }
}
```

`'env` comes from outside the closure that `scope` calls, so it outlives that closure’s body (10.14.8), and `Scope` is invariant in it. A thread may therefore borrow what existed before the scope, and never a local of the closure, which ends before the threads are joined.

[10.24.5] **Atomics.** `Atomic(T)`, in `core::atomic`, is `Sync`, for `bool`, raw pointers to types with a size, and the integers of 8, 16, 32, and 64 bits, where one of 64 bits is an error on a target with 32-bit pointers. Its methods are `load`, `store`, `swap`, and `compare_exchange`, and for integers `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, and `fetch_xor`, which wrap around. Each takes an order with the meaning of the C++20 memory model, of a type that has only the orders the operation can have: `LoadOrder` is `relaxed`, `acquire`, or `seq_cst`; `StoreOrder` is `relaxed`, `release`, or `seq_cst`; and `Order`, for what reads and writes, has these and `acq_rel`. So `n.load(.release)` does not compile. `compare_exchange(old, new, order, failed)` takes a `LoadOrder` for when it stores nothing, and gives the value before as a `T!T`. `get_mut(a: &mut Self): &mut T` gives the value for ordinary use, since no other thread reaches an atomic that is borrowed `&mut`. A fence is `core::atomic::fence(order)`. Atomics may be used in statics (10.18.2).

[10.24.6] **Synchronization types.** `Arc(T)` is a library type in `base`, built on atomics. `Mutex(T)`, `RwLock(T)`, `Condvar`, and `Once` are library types in `std`, built on atomics and the operating system. A lock returns a guard that borrows the lock and gives `&mut T`. Since nothing unwinds (10.23.1), locks have no poisoning. Cloning an `Arc` whose count is at its limit panics, as counting past it would let leaked handles free a value in use; `Rc` counts with `+`, which traps.

[10.24.7] **Thread-local statics.** A `#[thread_local]` static is reached only through `NAME.with(|v| …)`, whose reference cannot escape the call, because a thread-local dies with its thread.

### 10.25 Execution at compile time

The compile-time interpreter runs this same model.

[10.25.3] **Drops are ordinary code.** The compiler emits calls to drop glue at every drop point (10.4.7), at compile time and at run time alike.

[10.25.4] **Undefined behaviour at compile time.** The interpreter executes `unsafe` code under the abstract machine of section 10.21, and reports undefined behaviour as a compile error when it reaches one. It detects at least out-of-bounds and dead-allocation accesses, provenance mismatches, misaligned accesses, reads of uninitialized bytes, invalid values, and every condition of 10.21.14. It does not look for violations of the aliasing model (chapter 15).

### 10.26 Rust soundness holes and the rules that close them

Each known class of soundness hole in Rust’s ownership and borrowing has a rule here that rules it out by construction.

| Hole class | How it arises in Rust | Closed by |
| --- | --- | --- |
| Implied bounds plus function-pointer subtyping (issue #25860) | A body assumes facts implied by its parameter types; subtyping a function pointer’s parameters instantiates them so the fact is false | 10.9.6 (checked at every instantiation, including coercions and indirect calls), 10.10.3 (function types invariant) |
| A trait object’s built-in impl overlapping a blanket impl (issue #57893) | A blanket impl and `dyn Trait`’s built-in impl disagree about an associated type | 10.13.8 |
| Impl methods more permissive than the trait | An impl’s signature or bounds differ from the trait’s, so generic code relies on a contract the impl does not keep | 10.13.1 |
| Type identity ignoring lifetimes | Downcasting through type ids that ignore lifetimes extends a borrow | 10.13.7, 10.15.1, 10.15.2 |
| Misuse of `#[may_dangle]` | An unsafe promise that a destructor does not read a parameter; without a separate `PhantomData` marker, what it drops is then not counted | 10.16.3: a type’s declaration decides it, by a list of what is allowed, and reflection needs a bound too (7.2.7), so there is no promise to make |
| Specialization on lifetimes | Impl selection that depends on lifetimes | 10.13.3, and no specialization |
| `Pin` | Pinning guarantees broken through `Deref` and coercion impls | No `Pin` type, and no self-referential data (10.9.3) |
| APIs relying on destructors running | Pre-1.0 scoped threads relied on a guard’s destructor; leaks broke them | 10.6.2, 10.19.6, 10.24.4 |
| Higher-ranked normalization and closure inference | Bugs in higher-ranked trait bounds and their inference | 10.14.7: no higher-ranked machinery |
| Match guards mutating the scrutinee | A guard changes the value being matched after a variant is chosen | 10.11.12 |
| Drop flags and conditional moves | A value moved on one branch only is dropped later by a hidden flag, so the source does not show when | 10.4.11: no drop flags; it is dropped at the end of the branches that keep it |
| Reserved mutable borrows (issue #164163) | An argument reassigns the reference a call has already reserved, and a borrow made through it is missed | 9.1.5: a call borrows last, so nothing is reserved |
| Types never checked for well-formedness (issues #100041, #151637) | An inferred, computed, or returned type skips the check that a body relies on | 10.9.6: every type is checked wherever it is used |
| A `'static` closure with a borrow in its result (issue #84366) | `F: 'static` is taken to mean that `F::Output` is as well | 10.9.4: a bound on a type says nothing about its associated types |
| Trait objects that break their trait’s bounds (issue #152607) | An associated type that a trait object fixes is not checked against the trait | 6.1.6 |
| Circular trait proofs (issue #135246) | A bound is used to prove itself | 6.6.6 |
| Constants that share data that is not `Sync` (issue #49206) | Every use of a constant gives one reference to every thread | 10.2.7, 10.18.5 |

**Regression tests.** The conformance suite carries Rust’s known unsound programs, translated to Hexlang, as programs that must be rejected, so none of these classes can return unnoticed.

**Limits of this table.** It closes every hole class known today; it is not a proof. A proof would build on the formal models of Rust: Oxide for the borrow checker and RustBelt for the unsafe boundary. This chapter states every rule precisely so that such a proof can be attempted.

## 11. Core library

[11.0.1] `core` is a package written in Hexlang that comes with the compiler. It declares the prelude (section 4.5), the core traits (section 6.4), and the functions and macros of sections 7.7 and 7.10. The language relies on it for these things, and for `Option` and `Result` (section 5.7), the range types that `a..b` and its other forms make, and the types of `core::macros`, which calls of macros and `quote` are made of (section 7.10). It holds nothing that a library could hold as well (11.5.8), and nothing of an operating system.

[11.0.2] The reference for everything in `core` and `base` is a document of its own, Hexlang Core Library: lists, strings, format strings, maps, iterators, and the numeric and vector operations. It is sections 11.1 to 11.10 of this definition, and rules named here as 11.x.y are found there.

## 12. Trap codes, builds, names, and limits

### 12.1 Trap codes

[12.1.1] A trap is deterministic, happens at the point of the failed check, and ends the program (section 10.23). None of the program’s code runs afterwards, apart from the trap handler (14.6.1). Each trap has a code, so that a report can tell which check failed. Each code is that of a check of the language, except 6, which carries a message instead of a code of its own. A library that finds the same thing wrong, as `List::insert` does with an index past the end, may trap with that check’s code (11.5.6). From the first release on, codes are never reused or renumbered.

| Code | Trap |
| --- | --- |
| [12.1.2] 1 | Integer overflow, including `MIN / -1` and a shift amount that is negative or at least the bit width |
| [12.1.3] 2 | Integer division or remainder by zero |
| [12.1.4] 3 | Index, range, count or length out of bounds |
| [12.1.5] 4 | A `str` sliced or truncated off a character boundary |
| [12.1.6] 5 | Out of memory, raised by a trapping allocation wrapper (10.20.6) |
| [12.1.8] 6 | `@panic(msg)` (7.7.40), with its message: every failure that is not a check of the language, in `core`, in a library, or in the program |

### 12.2 Incremental builds

[12.2.1] **Build cache.** `hex` keeps what it works out about each item, such as a function’s signature, its checked body, and its code, in the directory `.hex` beside the root file, with what each result depended on. A later build redoes only the results that a change can affect, and stops where one comes out as it was: changing a function’s body compiles that function again, and its callers only when something they depend on changed. An instance of a generic function is compiled once for a program, however many packages use it. Deleting the directory only makes the next build do everything. `hexc --no-cache` neither reads nor writes it.

### 12.3 Canonical names and type ids

- [12.3.1] **Canonical name:** a type's text with every named type written by its full path, then any arguments in parentheses, separated by a comma and a space and written the same way: `game::Grid(i32, &game::P)`. Items of the prelude are written by name alone, and aliases as what they stand for: `List(i32)` is `base::list::ListIn(i32, Global)`. Origins are left out, but for those that 10.15.1 keeps, which are written with the position of the parameter they name, as in `fn(&i32, &i32): &'0 i32`. A closure's type is written by its position among the closures of the body that holds it, that body's path and arguments, then its parameters and result: `closure#0 in game::run(i64): i64`, so two closures of one signature are different types. A declared function's type is written as `fn`, then the function's path and arguments, as in `fn game::double`.
- [12.3.2] **Type ids:** the type id of a type is a 64-bit hash of its canonical name, so the same type has the same id everywhere. Two types of one program with one id are an error that names both, so a collision of the hash is never a wrong cast.

### 12.4 Wide references and vtables

[12.4.1] A `&[T]` or `&str` is the address of the first element, then the length. A `&any(…)` is the address of the value, then the address of one vtable for each listed trait in the type's order, or of one for the bare `any`. Raw and owning pointers to these types are the same.

A vtable belongs to one concrete type seen as one trait, or as the bare `any`, and sits in static data:

1. [12.4.2] a header: the type id, which has 64 bits on every target, and then, in a word each, the size, the alignment, and the address of the type’s drop glue, or 0 when dropping it does nothing, so every vtable also serves as one for the bare `any`;
2. [12.4.3] the words of the vtable for the trait's first supertrait, inline, so the vtable also serves for that trait and, in turn, its first supertrait;
3. [12.4.4] the address of each dynamic method of the trait, in declaration order, called with the data address first;
4. [12.4.5] the address of the same type's vtable for each other supertrait, in declaration order.

[12.4.6] A first supertrait whose own chain of first supertraits leads back to the trait is reached by address instead, so every layout is finite and the same wherever it appears. The vtables of a type are generated at the coercion that makes the trait object, for each listed trait and the supertraits they reach. A dynamic call or upcast follows a route fixed at compile time: one of the reference's vtable words, then zero or more supertrait addresses, then a method slot.

### 12.5 Implementation limits and implementation-defined behaviour

[12.5.1] A well-formed program behaves the same on every implementation except in what this section lists. Each item says what is guaranteed, what is left to the implementation, and what hex does.

- [12.5.2] **Compile-time limits.** One evaluation runs a limited number of steps and nested calls and allocates a limited amount of memory; going past a step or call limit is a compile error that names it, and past the memory limit, trap 5. A limit or a trap met inside `core`'s code is reported at the program's own statement that led there, and a trap in a function with `#[at_caller]` as 4.6.29 says. hex allows 10 million steps, 512 nested calls and 256 MiB. A step is one statement or terminator of the compiler's mid-level form (MIR), counted on the body as lowered, before inlining. The steps up to the next jump are counted together before the first of them runs, so the step limit is reported at that one. `hexc run --comptime`, which runs a `main` without parameters in the interpreter and shows its notes (7.7.43), allows 1,000 million steps. A program that needs more than the limits is outside the guarantee of section 1.2.
- [12.5.3] **Sizes and layout.** The sizes in section 5.1 are guaranteed. So are the sizes of `#[repr(C)]` types, of structs (5.3.7), and of optionals (5.7.3). The order of the fields of a struct without `#[repr(C)]` is hex's own and may change between versions. Within one version a type has one layout, on every target with the same pointer size and at compile time, which the compiler works out itself: `sizeof`, `alignof`, `layout`, `@offsetof`, and `@tagoffset` report it, and generated code follows it.
- [12.5.4] **NaN bits.** Which NaN a float operation gives, its sign included, depends on the machine, as in WebAssembly: `0.0 / 0.0` gives the bits `0xfff8000000000000` on x86 and `0x7ff8000000000000` on ARM. Only `to_bits`, `Ord::cmp` and hashing can tell NaNs apart.
- [12.5.5] **Hash values and map order.** The values `DefaultHasher` gives, and so the order a map's entries are visited in, are hex's own and may change between versions. Within one version they are the same on every run, on every machine, and at compile time.
- [12.5.6] **Generic growth.** Generic code that uses itself with ever larger arguments, as `f<T>` calling `f<&T>` or `f<N>` calling `f<N + 1>` does, has no last instance. hex stops a chain of instances when its argument types nest more than 64 levels deeper than those of the instance made by the use, in code without generic arguments, that started the chain, or when an item is nested in instances of itself more than 512 times along it. Either is a compile error at the use that started it, naming the limit. Types written out are not limited: a type nested 70 levels deep is passed to generic code as any other.
- [12.5.7] **Type sizes.** A type's size must be at most `isize::MAX` bytes. Every value a body holds or computes, every type given to `sizeof`, `alignof` or `layout` is checked; a larger one is a compile error where it is written, with a note at the use that makes the instance when generic code makes it, as for values in types (5.4.5).
- [12.5.8] **Unrolling.** One body makes at most 65,536 copies of `comptime for` bodies (7.5.4) and `comptime` match arms (9.12.16) in all: each loop makes one copy per item, each arm one per value or variant, and one inside another makes its copies once for each copy of the one around it. A loop or an arm that would go past the limit is a compile error there, found before any of its copies is made.

## 13. Traps and arithmetic

[13.0.1] A trap ends the program at the operation whose check failed (section 10.23), or in a shader, the thread (14.9.23). Any function may trap.

### 13.1 What can trap

[13.1.1] **Trapping operations.** Only these operations can trap, each with the code section 12.1 gives:

| Operation | Traps when | Code |
| --- | --- | --- |
| Integer `+`, `-`, `*`, unary `-` | the result overflows | 1 |
| Integer `/` | the divisor is 0, or the operands are `MIN` and `-1` | 2, or 1 |
| Integer `%` | the divisor is 0 | 2 |
| `<<`, `>>` | the amount is negative or at least the bit width | 1 |
| Counted ranges `a..+n`, `a..+=n` | `a + n` overflows (9.7.7) | 1 |
| Indexing or slicing an array, slice, or `str` | an index or bound is out of range | 3 |
| Slicing a `str` | a bound is off a character boundary | 4 |
| `copy_from`, `copy_within` | the lengths differ, or a range is out of bounds | 3 |
| `@panic` | always | 6 |
| Allocation through a trapping wrapper, as `alloc` and `push` | there is no memory (10.20.6) | 5 |

[13.1.3] **Nothing else traps.** Casts (9.5.1), float arithmetic (9.3.6), comparisons of primitives, field access, union field reads (9.7.3), pattern matching, borrows, and moves never trap. A loop that never ends is not a trap. Running out of stack and hardware faults caused by `unsafe` code are failures of the environment, not traps (10.23.6).

### 13.2 Arithmetic forms

[13.2.1] Each integer operation that can fail comes in up to five forms:

- **Checked**, as in `a + b`, `a / b`, `a << n`: traps on failure (13.1.1).
- **Wrapping**: `a +% b`, `a -% b`, `a *% b` give the result modulo 2 to the power of the type’s bit width.
- **Saturating**: `a +| b`, `a -| b`, `a *| b`, `a <<| n` give the result clamped to the type’s range.
- **Fallible**: `a.checked_add(b)` and its siblings give `.none` where the checked form would trap (13.2.4).
- **Unchecked**: `unsafe { a.unchecked_add(b) }` and its siblings; failure is undefined behaviour (13.2.5).

Only the checked form can trap.

[13.2.2] **Wrapping and saturating operators** apply to the primitive integer types only, with both operands of the same type (9.3.1), and have no traits: a user type offers named methods instead. Each binds as tightly as its plain counterpart: `+%`, `-%`, `+|`, and `-|` with `+`; `*%` and `*|` with `*`; `<<|` with `<<`. Each has a compound assignment form: `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=`, and `<<|=`.

[13.2.3] **`<<|`** takes an amount of an unsigned integer type. `a <<| n` is `a` shifted left by `n` bits when no bit of the value is lost, and otherwise the type’s largest value for a positive `a` or its smallest for a negative one; `0 <<| n` is 0 for every `n`.

[13.2.4] **Fallible methods.** Every integer type has the methods `checked_add`, `checked_sub`, `checked_mul`, `checked_neg`, `checked_div`, `checked_rem`, `checked_shl`, and `checked_shr`. Each gives a `?T` that is `.none` exactly when the checked operation would trap.

[13.2.5] **Unchecked methods.** Every integer type has the `unsafe` methods `unchecked_add`, `unchecked_sub`, `unchecked_mul`, `unchecked_neg`, `unchecked_div`, `unchecked_rem`, `unchecked_shl`, and `unchecked_shr`. Calling one where the checked operation would trap is undefined behaviour (10.21.14).

[13.2.6] **Every build checks.** Checked arithmetic is checked in debug and release builds alike; no build mode turns it into wrapping or undefined behaviour (10.1.5). The one exception is a shader that the program makes with `unsafe` to have no checks in a release build (14.9.24).

## 14. Targets

[14.0.1] A target is what a program is compiled for: a hosted platform or a freestanding one. A program for either may hold shaders, which are compiled for a target of their own (section 14.9). A program means the same on every target (10.1.5); this chapter lists what differs.

### 14.1 Kinds of target

[14.1.1] **The targets.**

| Target | Operating system |
| --- | --- |
| Hosted: Linux, Windows, macOS, OpenBSD | the platform’s |
| Freestanding | none, as in a kernel or on a microcontroller |

[14.1.2] **Back ends.** Native code is generated directly or through the C back end (14.3.3). A build for development uses a back end that compiles fast, and a release build one that optimizes. The back end never changes what a program means.

[14.1.3] **The target description.** `core::target` declares compile-time constants that describe the target: `ARCH`, an `Arch`, such as `Arch::X86_64`; `OS`, a `?Os`, `.none` for freestanding targets; `POINTER_BITS`, a `u32`; and `ENDIAN`, an `Endian`. Code chooses target-specific paths with `comptime if` on them (section 7.5).

[14.1.4] **Processor features.** A variant of `core::target::Feature` is what only some processors of an instruction set have, as `avx2` and `fma` on `x86_64`, and `crc` on `aarch64`. One that every processor with another has comes with it, as `avx` with `avx2`. Two questions may be asked about one:

- [14.1.5] **At compile time,** `core::target::has(f)` tells whether every processor has `f` that the program is built for, so `comptime if` chooses code for it. `hexc build --cpu x86-64-v3` builds for any with at least what that name stands for, and `--cpu native` for the machine that builds it. Without `--cpu` a program is for every processor with the instruction set. On a processor with less than it is built for, a program has undefined behaviour.
- [14.1.6] **At run time,** `std::cpu::has(f)` tells whether the processor has `f` that the program runs on. It is asked once. `core::cpu::has(f)` is the same for a library that has no system to ask: it knows what the processor tells by itself, which only `x86_64` does. Code that runs at compile time may call that one, and it gives what `core::target::has(f)` does.

[14.1.7] **Functions for some processors.** A function marked `#[target_feature(f, …)]` (4.6.22), and each closure in it, is compiled for processors that have these features too. To run it on another is undefined behaviour (10.21.15), so a call of it needs an `unsafe` block, except in a function marked with features that include or bring all of them. What the program is built for does not change that, so the same code is right with and without `--cpu`. A function marked `#[inline(always)]` is a part of its caller, so when it is called from there, by its name or through a value, it is compiled for those processors too, as what `core` has for vectors is, and so is each closure in it. The usual pattern asks first:

```
fn add_scaled(to: &mut [f32], from: &[f32], by: f32) {
    if cpu::has(.avx2) and cpu::has(.fma) {
        // SAFETY: the processor has both.
        unsafe { add_scaled_wide(to, from, by); }
    } else {
        for i in 0..to.len() { to[i] = from[i].mul_add(by, to[i]); }
    }
}

#[target_feature(avx2, fma)]
fn add_scaled_wide(to: &mut [f32], from: &[f32], by: f32) {
    for i in 0..to.len() { to[i] = from[i].mul_add(by, to[i]); }
}
```

[14.1.8] **What follows from that.** As a value, such a function is an `unsafe fn`, so it is no `main`, no start function, and no trap handler. A method of a trait has the attribute only if it is an `unsafe fn`, since code that knows only the trait may call it. The function is inlined only into code for the same features, so it is not `inline(always)`. Reaching one in a program for an instruction set without its features is an error, so code chooses it with `comptime if` on `core::target::ARCH`, as it does an assembly block (14.8.2).

[14.1.9] **Constants that a build sets.** `#[config]` (4.6.30) marks a constant of a module that a build may give another value:

```
#[config]
pub const NUM_THREADS: u32 = 4;
```

`hexc build --set game::NUM_THREADS=8` makes it 8. Its name is the path where it is declared, from the name of its package, so no two are the same, and a build may set one of any package of the program. It has no parameters, and its type is written: an integer, a float, `bool`, `char`, `&str`, or a union without values. It has one value in the whole program, in the lengths of arrays and in code that runs at compile time too. The value in the source is checked in every build, and computed only in one that sets no other, so `@panic("set game::KEY")` there makes the constant one that every build must set.

[14.1.10] **How a value is written.** A number and a `bool` are as in the source, with a `-` before the number where it needs one. A text is all that comes after the `=`, a `char` is that character, and a variant is its name, all without quotes, escapes, or a dot. A name that is no constant with the attribute is an error, and so is a value that is not one of its type. Code cannot read the environment that it is built in. So what a program is made from is in its source, its manifest, and the command, which may pass on a variable, as `--set game::COMMIT=$COMMIT` does.

[14.1.11] **Values in the manifest.** The manifest of the root package may set constants too (4.1.8). Each table in `set` is a package or a module:

```
[set.game]
NUM_THREADS = 8
sound.VOICES = 64
```

What `--set` gives comes before that. What the manifest of a dependency sets is only for builds in which that is the root package.

[14.1.12] **Choosing a target.** `hexc build --target aarch64-linux` builds a program for another machine than this one. A target is named by its instruction set and its operating system, as `core::target` names them, with `none` for a program without a system. There are `x86_64`, `aarch64`, and `riscv64` for `linux` and for `none`, `x86_64` and `aarch64` for `windows`, and `arm` and `riscv32` for `none`. Without `--target` a program is for the machine that builds it. The manifest of the root package may name the target and the processor (14.1.5) that the program is always for, as `target = "aarch64-none"` and `cpu = "armv8.1-a"` do.

`--target` comes before both, since that processor belongs to that target, and `--cpu` before `cpu`.

[14.1.13] **32-bit processors.** `arm` is a Cortex-M3 or any later processor of that family, and `riscv32` one with multiplication, atomics, and short instructions (`rv32imac`). A pointer has 4 bytes there. Some have instructions for `f32` alone, and some for no float, which the features `fp32` and `fp64` tell. A program that uses a float at run time is an error unless `--cpu` names processors that have it, as `cortex-m4` has `f32` and `cortex-m7` both, so a float operation is never a slow call that nothing shows. Code that runs at compile time may use both everywhere. The two decide how a float is given to a function, so they are for a whole program, and `#[target_feature]` cannot name them.

### 14.2 Pointer-sized integers

[14.2.1] `isize` and `usize` are signed and unsigned integers as wide as a pointer on the target: 8 bytes on 64-bit targets, and 4 on 32-bit ones and in shaders. They are types of their own, distinct from the fixed-width integers even where the sizes match, so code that compiles for one target compiles for every target.

[14.2.2] Addresses, layouts, and pointer offsets use `usize` (sections 10.20 and 10.21). So do lengths, capacities, and indexes (9.7.4).

### 14.3 No C library

[14.3.1] **The rule.** None of `core`, `base`, and `std` uses a C library on any target. A program may still link one through its own `extern "C"` declarations (section 10.22); nothing in Hexlang requires it. It names the library that has a function of C, as with `#[link("c")]` (10.22.13), since no program is linked with one by itself. The end of the process runs nothing of that library, so what C keeps to write later is lost, unless the program calls `fflush` before.

[14.3.2] **Code-generator helpers.** The routines a code generator calls on its own are defined in `core`, in Hexlang, under the names the code generator expects. They are `memcpy`, `memmove`, `memset`, and `memcmp`; and `floor`, `ceil`, `trunc`, `round`, `fmod` for `%`, and `fma` for `mul_add`, each also with an `f` at its end for `f32`, for processors without an instruction that does the same. `__popcountdi2`, `__clzdi2`, `__ctzdi2`, and `__bswapdi2` do the same for the bits of an integer. A 32-bit processor gets those for 64-bit integers too: shifts, division, comparisons, and what turns one into a float or a float into one. On `x86_64` they ask the processor once what it has, unless the program is built for that (14.1.5), and use AVX2 and FMA where it has them. They are always optimized, never trap, and are seen by no library that the program is linked with. A program that gives a function of its own one of these names (4.6.21) has that one instead.

[14.3.3] **The C back end** includes no header, and links what it makes with `-nostdlib` or the equivalent.

[14.3.4] **Mathematics and text.** Floating-point functions such as `sqrt` and `sin`, float parsing, and float formatting are written in Hexlang, with no `libm` and no `printf`.

### 14.4 The operating-system interface

[14.4.1] **How `std` reaches the system.**

| Target | Interface |
| --- | --- |
| Linux | raw system calls |
| Windows | `kernel32`, which is a system library rather than a C library; Windows keeps no stable system-call numbers |
| macOS, OpenBSD | none yet, and `std` says so when it is compiled for one of them. It will be the system library, `libSystem` or OpenBSD’s `libc`, used only as a table of system calls, since these platforms support no other way into the kernel; `std` uses none of its other functionality |
| Freestanding | none: `core` and `base` are available, and not `std` |

[14.4.2] **System-call stubs.** Raw system calls are made with assembly (section 14.8): each stub in `std` is an ordinary function holding one block that binds the call’s number and arguments to the registers the platform uses.

[14.4.3] **The default allocator.** `std` declares a global allocator (10.20.4). It gets 4 MiB at a time from the system, with `mmap` on Linux and `VirtualAlloc` on Windows, and divides them into pages whose blocks all have one size. Each page belongs to one thread. So a thread takes blocks and gives them back, its own or another’s, mostly without waiting for another. The pages of a thread that has ended go to the next one that begins to use the heap. A block of more than 64 KiB has whole units of 64 KiB, and one of more than 2 MiB is from the system by itself. For both, threads take turns. Some of what is given back is kept for later blocks: a page of each size for each thread, 64 MiB of empty parts, and 8 of the largest blocks, with at most 64 MiB together. The rest goes back to the system.

### 14.5 Hooks and entry points

[14.5.1] **Hooks.** A program has at most one global allocator (10.20.4), one start function (14.5.3), and one trap handler (14.6.1). Each is a hook: any package may declare it, once, with its attribute. `core` declares none of them, so it knows no operating system, and `std` declares all three.

[14.5.2] **Which one is used.** When several packages of a program declare the same hook, the one used is that of the package that depends, directly or not, on all the others. If there is no such package, that is an error, which the root package ends by declaring its own.

[14.5.3] **The start function.** `#[unsafe(start)]` marks the function that a program begins with. Its first parameter is a `*usize`, its second is of a function type, and its result is `never`. It may be generic. A program begins with a few instructions that the compiler supplies for each instruction set, which align the stack and call the start function. On Windows, where the system calls a program, they are a function. The first argument is the address that the stack had at that moment, where some systems leave the command-line arguments, and the second is the root package’s `main`. The call is checked as if it were written in the root package, so the start function’s signature says what `main` takes and gives. Nothing of the program runs before the start function, so it must set up what the rest relies on, such as thread-local statics (10.24.7). The compiler cannot check that it does, so the attribute is `unsafe` (4.6.1).

[14.5.4] **`main`** is a `pub fn` at the root of the root package. Its name is the only thing about it that the language fixes. A program that has a start function and no `main`, or a `main` and no start function, is an error, and so is a `main` that the start function cannot be called with. `std`’s start function takes a `main` without parameters whose result implements `std::Exit`, which gives the process’s exit status:

```
pub trait Exit { fn code(x: Self): i32; }

#[unsafe(start)]
fn begin<T: type(Exit)>(stack: *usize, main: fn(): T): never {
    // SAFETY: this is the first thing that the program does.
    unsafe { sys::begin(stack); }
    exit(main().code())
}
```

`void` gives 0, an `i32` itself, and a `T!E` what its value gives, or 1 after its error is written to the standard error stream. A library that wants another `main`, such as an engine whose programs are given a world, declares a start function whose second parameter says so.

[14.5.5] **An entry point of your own.** A program may have neither a start function nor a `main`, and supply its own entry point: a `#[naked]` function (14.8.8), which the linker finds by the symbol that `export_name` gives it (4.6.21), `_start` on Linux and without a system, and `mainCRTStartup` on Windows, or which a table that the processor reads names, such as a Cortex-M vector table, a `static` that `link_section` places in its own section (4.6.20).

[14.5.6] **A library for C** (10.22.18) uses the allocator and the trap handler that 14.5.2 finds, and no start function.

### 14.6 Traps on each target

[14.6.1] **The trap handler.** `#[trap_handler]` marks the `fn(info: &TrapInfo): never` that runs when the program traps, on every target, but not when a shader does (14.9.23). It runs on the thread that trapped, while other threads go on, and it must not return. Its `TrapInfo` has the trap’s `code`, a `message`, which is a panic’s own, or else says what failed, as `integer overflow` does, and the `file`, `line`, and `column` of the failed check. A trap inside the handler calls the handler again, so a handler that may trap must tell that by itself. A program without a handler stops at the processor’s breakpoint or halt instruction, and reports nothing.

[14.6.2] **`std`’s handler** writes the message and the place to the standard error stream, then ends the process abnormally, with the status the platform gives an aborted process. A trap inside it ends the process at once. On a microcontroller, a handler usually logs and resets.

[14.6.3] **Running out of stack** is caught on every target, since a stack that grew into other memory would break safe code. A hosted target has a guard page at the end of every stack. A freestanding program’s manifest says what catches it: the processor’s stack limit register, or a stack placed at the low end of RAM, so that running off it faults. A build without an answer is an error. A function whose frame is larger than the guard touches it one step at a time, so that none jumps past the guard.

### 14.7 Threads

[14.7.1] On hosted targets, `std`’s threads are the operating system’s. A freestanding target has no `std` threads; `core`’s atomics (10.24.5) are available where the processor has atomic instructions.

### 14.8 Assembly

[14.8.0] Assembly comes in two forms. An **inline block** is a statement inside an ordinary function: the compiler puts values in registers and arranges the code around it. A **naked function** is a whole function whose body is only instructions, with no frame, prologue, or epilogue but what they build. In both, the instructions are written as code, not in strings, and reach the assembler exactly as written.

```
fn write(fd: i32, data: &[u8]): isize {
    mut ret: isize = 1;
    unsafe {
        asm x86_64 [rax: mut ret, rdi: fd, rsi: data.as_ptr(), rdx: data.len(), rcx: _, r11: _] {
            syscall;
        }
    }
    return ret;
}

fn irq_disable(): u32 {
    primask: u32;
    unsafe {
        asm arm [r0: mut primask] {
            mrs r0, PRIMASK;
            cpsid i;
        }
    }
    return primask;
}

#[naked]
#[unsafe(export_name("Reset"))]
#[unsafe(link_section(".text.reset"))]
extern "C" fn reset(): never {
    unsafe {
        asm arm {
            // CPACR |= (0xF << 20): full access to the FPU
            movw r0, 0xED88;
            movt r0, 0xE000;
            ldr r1, [r0];
            orr r1, r1, (0xF << 20);
            str r1, [r0];
            dsb;
            isb;
            bl init;
            b main_loop;
        }
    }
}
```

- [14.8.1] **Instruction sets.** `asm x86_64`, `asm aarch64`, `asm arm`, `asm riscv32`, and `asm riscv64` name the instruction set a block is written in; `arm` is T32 on M-profile cores and A32 or T32 elsewhere, as the target says. The compiler knows how each one writes operands, which names are registers, and which few instructions change a register that they do not name (14.8.9). The assembler of the back end does the rest: it checks and encodes them, and its errors are reported at the block's lines. `asm spirv` is for shaders, and 14.9.27 says how it differs.
- [14.8.2] **Other instruction sets.** Every block is parsed on every build, whatever the target, and its bindings, names, and addresses are checked. The assembler sees its instructions only when a program for its instruction set reaches it. Reaching a block for another one is an error, so code chooses blocks with `comptime if` on `core::target::ARCH` (14.1.3). Reaching any block at compile time is an error at the block.
- [14.8.3] **Writing instructions.** An instruction is its mnemonic and operands as the vendor manual writes them, destination first, so x86 uses Intel order, ending in `;`. The manual’s sigils `#`, `$`, and `%` are not written. An immediate is any compile-time integer expression. A memory operand is `[base + index * scale + offset]` in the shapes the instruction set has, with writeback forms as in the manual, and its width is written as a type, `[rdi + 8]: u32`, where no other operand gives it. Register lists are written `{r4, lr}`. `name:` declares a label local to the block. The name of a Hexlang function or static is its symbol, usable as a branch target or an address. On `x86_64`, where a bare name would mean what is at it, one stands alone only after a jump or a call, and elsewhere in an address: `[rip + NAME]`, with `lea` for the address itself. A name that stands for nothing in the program is a word of the assembler, as `PRIMASK` is, but on `x86_64`, which has no such words, it is an error. Instructions are never reordered, removed, or merged, and a block is never removed.
- [14.8.4] **Bindings.** The list before the block says what it uses. A name that is a register of the instruction set is that register; any other is a name for a register the compiler chooses, which the block then uses by that name. No register is bound twice, and no local is named inside a block except through a binding.
  - `rdi: e` puts the value of `e` in the register first.
  - `rax: mut p` does that when the place `p` holds a value, and stores the register in `p` afterwards. `p` must be `mut` or still uninitialized, and is initialized after the block.
  - `rcx: _` binds no value. It says that the block changes the register. With a name that is no register, as in `t: _`, it is one more register for the block to use.
  - The stack pointer, the program counter, a register that is always 0, and those that the platform keeps for itself are not bound. Nor is the one that the compiler may reach the locals of a function through, `rbp`, `x29`, or `s0`, and only a naked function names that one.
- [14.8.5] **Values.** A bound value is an integer, float, `bool`, `char`, all-void union, raw pointer, or reference. The register’s view comes from the type: a `u32` is `eax` or `w9`, and a `u64` is `rax` or `x9`. A value that is larger than its register is an error, and one that is smaller is in its low part. What a block leaves in a `mut` binding must be a valid value of the place's type (10.21.10).
- [14.8.6] **What a block changes.** The compiler takes a block to change every register it binds or names, the flags, and all memory that code outside the function could reach or that a bound pointer or reference leads to. So leaving out `mut` loses a result but breaks nothing around the block. A register that an instruction changes without naming it, as `syscall` does `rcx` and `r11`, must be bound, with `_` where nothing else binds it.
- [14.8.7] **Always `unsafe`.** A block needs an `unsafe` block around it. Its obligations are to bind every register it changes without naming, to follow the abstract machine (section 10.21) and the memory model (section 10.24) in the memory it touches, to leave the stack pointer and floating-point control registers as it found them, to align the stack and bind every register the platform’s C calling convention lets a callee change when it calls, and to leave only by falling off its end. Breaking one is undefined behaviour (10.21.15). The function around a block that writes the stack pointer has no red zone.
- [14.8.8] **Naked functions.** `#[naked]` (4.6.23) marks a function whose body is exactly one `unsafe` block holding one assembly block. It must be `extern "C"` and not generic. The compiler emits its symbol, alignment, and section, the instructions, and line information for each, and nothing else: no prologue, epilogue, saved registers, or spills. It is never inlined or duplicated. Arguments arrive where the platform’s C calling convention puts them, and the result leaves the same way; the parameters’ names document the interface and are not operands, and the block has no bindings. Every register may be read and written, so nothing has to be bound. Every path must end in a return instruction, a branch to a symbol, or an instruction that does not return; a block that does not end with one of these is an error. Following the convention, keeping the registers it preserves, balancing the stack, and aligning it at calls are the body’s obligations. A call of a naked function is as safe as any call of a function with its signature.
- [14.8.9] **Hidden changes.** A block that has one of these, and neither binds nor names each register beside it, is an error that says what to add. For any other instruction, 14.8.7 makes it the author's to know. A naked function is free of this, as it has nothing to bind.

| Instruction | What it changes |
| --- | --- |
| `syscall` | `rcx`, `r11` |
| `cpuid` | `rax`, `rbx`, `rcx`, `rdx` |
| `rdtscp` | `rax`, `rcx`, `rdx` |
| `rdtsc`, `rdmsr`, `rdpmc`, `rdpkru`, `xgetbv`, `cmpxchg8b`, `cmpxchg16b`, and `mul`, `imul`, `div`, and `idiv` with one operand | `rax`, `rdx`; only `rax` when that operand is a byte |
| `cmpxchg`, `cbw`, `cwde`, `cdqe`, `lahf`, `xlatb`, `xbegin` | `rax` |
| `cwd`, `cdq`, `cqo` | `rdx` |
| `loop` and its forms, `pcmpestri`, `pcmpistri` | `rcx` |
| `pcmpestrm`, `pcmpistrm` | `xmm0` |
| `movs`, `cmps`, `stos`, `scas`, `lods`, `ins`, and `outs` of any width | those of `rsi`, `rdi`, and `rax` that it uses, and `rcx` after a `rep` |
| `bl` and `blr` of `aarch64`, `bl` and `blx` of `arm`, and `call`, `jal`, and `jalr` of `riscv32` and `riscv64` with one operand | the register with the address to return to: `x30`, `lr`, or `ra` |

### 14.9 Shaders

[14.9.1] **What a shader is.** A shader is code for a GPU. It is made of ordinary functions, which are compiled to SPIR-V for Vulkan 1.4, and it is the value of a constant: a function of the library `gpu` takes the functions and gives the compiled shader, which is static data of the program. Nothing else marks code as part of a shader: there is no attribute, no binding, and no static for it. So far, hex makes compute shaders. It has no other stage, no images, and no `asm spirv` yet.

```
struct Args { input: Slice(f32), output: SliceMut(f32), scale: f32 }

fn scale(mut args: Args, id: ThreadId) {
    if id.x >= args.input.len() { return; }
    args.output[id] = args.input[id.x] * args.scale;
}

const SCALE: Compute(Args) = compute(scale, [64]);
```

[14.9.2] **A target of its own.** The functions of a shader, and all that they call, are compiled for a target whose `core::target::ARCH` is `.spirv` and whose `OS` is `.none`, whatever the program is for. So one function may be a part of the program and of a shader, and `comptime if` chooses what it does in each. Types, constants, and `comptime` code are worked out for the shader once more, and only for what it reaches. Macros run once, for the program.

[14.9.3] **What a shader cannot have.** Each of these is an error when a shader reaches it, and the error shows the calls that lead there:

- recursion;
- a call of a function that is not known at compile time, or through an `any(…)`;
- the global allocator;
- a static, though not a constant, or static data made from one;
- a foreign function, or an assembly block for another instruction set;
- an atomic operation or a fence that is `seq_cst`, or an atomic in memory of the GPU that is no integer of 32 bits;
- a raw union of which more than one field takes memory;
- a read or a write in memory of the GPU where a value may not be aligned, as by `core::ptr::read_unaligned`.

[14.9.4] **`usize` and `isize`** have 4 bytes in a shader.

**Stages**

[14.9.5] **Parameters and results.** The parameters of each stage come in one order: what the CPU gives, what the stage before gives, what the GPU gives, and what the threads of a group share. What a function returns goes to the next stage. A stage leaves out what it does not have:

| Stage | From the CPU | From the stage before | From the GPU | Shared by the group | Result |
| --- | --- | --- | --- | --- | --- |
| Compute | `Args` | what the phase before gave (14.9.10), if it gave anything | `ThreadId` | `&T` (14.9.11), or nothing | `void`, or a value for the next phase |
| Vertex | `Args` | | `VertexInput` | | `Vertex(V)` |
| Mesh | `Args` | what the task stage gave, if there is one | `ThreadId` | `&Mesh(V, VERTICES, TRIANGLES)` | `void` |
| Fragment | `Args` | `V` | `FragmentInput` | | colors, or an optional of them |

The library’s functions take functions of these types, so a stage that does not fit the one before it is an ordinary type error.

[14.9.6] **`Args`** is a type of the program’s own, one for all stages of a shader. Every thread gets the same value, and a `mut` parameter is the thread’s own copy. It has at most 256 bytes, which every GPU with Vulkan 1.4 takes. A larger one is an error, and what does not fit is reached through a `Ptr`.

[14.9.7] **From a vertex to a fragment.** `Vertex(V)` has the `position` of a corner, in clip space, and `data`, a `V`. The GPU finds the pixels of each triangle and blends the `data` of its three corners for each of them. `V` holds numbers, and structs and arrays of them. Only its `f32`s are blended, and an integer is that of the triangle’s first corner. The `position` in `FragmentInput` is that of the pixel in the window.

[14.9.8] **Colors.** A fragment function returns one color, or a struct with one for each image that is drawn to, in the order of its fields. It may return an optional of either, whose `.none` leaves the pixel as it was.

**Threads**

[14.9.9] **Threads and groups.** A compute or mesh function runs once for each thread, and threads run in groups of a size that the constant gives: `[64]` with a `ThreadId`, `[8, 8]` with a `ThreadId2`, and `[4, 4, 4]` with a `ThreadId3`. `id.x` counts through all threads, `id.group` tells the group, and `id.local` the place in it. A group has from 1 to 256 threads, with at most 64 in the third dimension, which every GPU with Vulkan 1.4 can run. A program says how many threads to run, never how many groups.

A GPU runs whole groups, so 1000 threads in groups of 64 are 1024. A function returns early in a thread that has nothing to do, as `scale` does.

[14.9.10] **Phases.** Threads of a group work together in phases. Each thread returns a value from one, and the next gets those of the whole group, in the order of `id.local`. Where a group has two or three dimensions, they are in the order of `id.index`, which counts row after row:

```
fn load(args: Sum, id: ThreadId): f32 {
    if id.x >= args.input.len() { return 0.0; }
    args.input[id.x]
}

fn add_up(mut args: Sum, values: &[f32; 64], id: ThreadId) {
    if group! := id.first_in_group() {
        mut total := 0.0f32;
        for v in values.iter() { total += *v; }
        args.sums[group] = total;
    }
}

const SUM: Compute(Sum) = compute(load, [64]).then(add_up);
```

All threads of a group end one phase before any begins the next. The compiler puts the barrier there, so no thread can miss it or read a value too early. A phase that returns nothing is the last one. `first_in_group` gives a `GroupId` to one thread of each group.

[14.9.30] **Reducing the values of a group.** `reduce` is `then` with a step in between: a first function makes one value of all that the group gave, and each thread is given that value in place of the array. This does what `SUM` above does, and is faster, since no thread has to go through all the values:

```
fn store(mut args: Sum, total: f32, id: ThreadId) {
    if group! := id.first_in_group() { args.sums[group] = total; }
}

const SUM: Compute(Sum) = compute(load, [64]).reduce(|values| values.sum(|v| *v), store);
```

The first function takes a `&Values(V, N)`, which has `sum`, `min`, `max`, `any`, and `all`. It is given no id, so every thread does the same in it, and none can be missing from a sum. The threads that the GPU runs together, a wave, do this with an instruction of their own. How many these are depends on the GPU, and changes nothing but the last digits of a sum of floats, and which of `0.0` and `-0.0` is the least or the greatest. A sum of integers traps when all of it does not fit, whatever a part of it comes to. When a check fails in this function, no thread of the group runs the second one.

[14.9.11] **Memory of a group.** Instead of giving values to each other, the phases of a compute shader may share one. Each then takes a `&T` last, with `T: type(Sync)`, which atomics change:

```
fn count(args: Histogram, id: ThreadId, bins: &[Atomic(u32); 16]) {
    if id.x >= args.pixels.len() { return; }
    bins[args.pixels[id.x] >> 28].fetch_add(1, .relaxed);
}

fn flush(args: Histogram, id: ThreadId, bins: &[Atomic(u32); 16]) {
    if id.local >= 16 { return; }
    args.totals[id.local].fetch_add(bins[id.local].load(.relaxed), .relaxed);
}

const HISTOGRAM: Compute(Histogram) = compute_shared([count, flush], [64]);
```

Each number in it starts as 0, so a type for which that may be no value, as a union or a `u32 is 1..`, is an error. Neither this value nor what a phase gives to the next may have a reference in it.

[14.9.12] **An id stays with its thread.** `ThreadId`, `ThreadId2`, `ThreadId3`, and `GroupId` are not `Send`. What a phase gives to the next is `Send` and `Sync`, and so is what a shader keeps in memory that other threads read. So a thread has no id but its own, which is what makes writing by one safe (14.9.15).

**Memory**

[14.9.13] **Shared data.** `Args`, and all that its addresses lead to, is shared by the CPU and the GPU, and nothing is converted: both use one type, with one layout. A type that is laid out differently in a shader is an error there, as is one that holds a `usize`, an `isize`, a reference, or a raw pointer.

[14.9.14] **Addresses.** `Ptr(T)` and `PtrMut(T)` are addresses in memory of the GPU. They are structs of the library with one `u64 is 1..`, so they and optionals of them have 8 bytes. `Ptr` implements `Deref`, and reading through it is safe. Writing through a `PtrMut` and moving one to another element is `unsafe`. A `Ptr(Atomic(T))` is enough to change an atomic.

[14.9.15] **Slices.** `Slice(T)` and `SliceMut(T)` are an address and a length. Any thread may read any element of a `Slice`, by a `u32`. A `SliceMut` is indexed by a `ThreadId` alone, so no two threads reach one element, and a `GroupSliceMut(T)` by a `GroupId`, for one element from each group. A thread that writes several has a type for them, as in `SliceMut([Vec2; 4])`.

[14.9.16] **On the CPU,** these are values as any other, which code may keep, copy, and pass to a shader. Reaching a read or a write through one is an error in code for the CPU, since the address is one of the GPU.

[14.9.17] **References.** `&T` and `&mut T` work as they do elsewhere, and lead to memory of the GPU or to a value of the thread. A value of a thread has no address on a GPU. So the compiler must know which variable a reference leads into, and code for which it does not is an error. Which element of that variable it is may be decided as the shader runs:

```
fn largest(values: &[f32; 4]): f32 {
    mut best := &values[0];
    for v in values.iter() { if *v > *best { best = v; } }
    *best
}
```

Here `best` always leads into `values`. With `r := if a > b { &a } else { &b }`, for two values of the thread, it could be either, and the shader chooses the value instead: `r := if a > b { a } else { b }`. Constants do not change, so a reference to one may lead to any other constant of its type, as in `NAMES[i]` for a table of texts.

[14.9.18] **What the CPU promises.** A shader cannot tell whether an address still leads to a value, whether two slices overlap, or whether an image is still there. Making a `Ptr`, a `PtrMut`, a slice, or an image from its parts is therefore `unsafe`. Whoever does it promises that, until the shader has ended, the memory holds valid values of `T`, and that nothing else uses what the shader writes.

[14.9.19] **Races.** The rules of section 10.24 hold between the threads of a shader. Threads of one group are ordered by phases, and any threads by atomics. What orders two shaders, or a shader and the CPU, is the library that runs them.

**Images**

[14.9.20] **Images and samplers.** `Texture2D(T)`, `Texture2DMut(T)`, `Texture3D(T)`, `TextureCube(T)`, `Texture2DArray(T)`, and `Sampler` are structs of the library with 4 bytes, as are optionals of them. Each is the number of an image or a sampler in a table that the program gives the GPU, so any number of them may be in `Args`, in a buffer, and in an array. `T` is what one read gives. When threads that run together may use different ones, the compiler tells the GPU so.

[14.9.21] **Reading.** `image.sample(sampler, uv)` chooses the level of detail from the pixels around, so it is an error outside a fragment function. It is also one in code that not all of those pixels may reach, as in an `if` on something that differs from pixel to pixel. `sample_level` is given the level, and works everywhere.

[14.9.22] **Writing.** A thread writes the pixel of its `ThreadId2` in a `Texture2DMut`, by `write(id, x)`, and reads it by `read(id)`. Any other pixel is `unsafe`. There is no `image[id]`, since a pixel has no address.

**Checks**

[14.9.23] **A trap ends the thread.** A check that fails in a shader ends the thread at that point, and nothing after it has an effect. Nothing outside an array or a slice is ever read or written. When the group has another phase, no thread of the group begins it. A pixel stays as it was, and what is drawn of a triangle with that corner is not specified. There is no trap handler. What else happens depends on the build:

- In a debug build, the whole work on the GPU ends, and Vulkan reports that the device is lost. The program can then read the message, the place of the check, and which thread it was (11.16.20). Of the values in the text of a panic, a shader gives numbers, `bool`s, and characters, and any other is shown as the `{...}` that is written. This needs the extension `VK_KHR_shader_abort`, for which the shader has code of its own; on a GPU without it, a debug build does what a release build does.
- In a release build, all other threads go on, and nothing is reported.

[14.9.24] **Shaders without checks.** `compute_unchecked` and its siblings make a shader whose release build leaves out the checks of 13.1.1, but for `@panic`. They are `unsafe`: a check that would have failed is undefined behaviour, and may overwrite any memory that the program has on the GPU. A debug build still checks.

[14.9.25] **Floats.** An `f32` may be NaN or an infinity in a shader, as elsewhere. The last digits of a result may differ from those on the CPU, and between two GPUs: `(a * b) + c` may be rounded once instead of twice, division and square roots may be off by a few of the last digits, and numbers too small for the usual form may be taken for 0.

**Underneath**

[14.9.26] **All of SPIR-V.** The library is made of four things that `core::spirv` has, for whoever writes such a library or needs an extension that it does not have: a variable of any storage class with any decorations, an entry point of any stage with any modes, a type of any `OpType…` instruction, and assembly.

[14.9.27] **`asm spirv`** is an assembly block (14.8) of SPIR-V’s instructions. There are no registers, so every name in it is a value, or one that an instruction makes. An operand that is a type is a type of Hexlang.

[14.9.28] **What the GPU must have.** Vulkan 1.4 with `shaderInt64`, by which addresses are computed, is enough for a shader without images. One with images needs `VK_EXT_descriptor_heap`. A shader that uses more, such as `f64`, says so, and the library that runs shaders does not load it on a GPU without that. A program that runs shaders by itself turns on `bufferDeviceAddress`, `vulkanMemoryModel`, `shaderInt64`, and `shaderZeroInitializeWorkgroupMemory`, and what else the capabilities of the module ask for, such as `storageBuffer8BitAccess` for a `u8` in memory. In `reduce`, numbers of 64 bits need `shaderSubgroupExtendedTypes`. The code of a debug build that reports a check also needs `VK_KHR_shader_abort`, and the two extensions which that builds on: `VK_KHR_device_fault` and `VK_KHR_shader_constant_data`.

[14.9.29] **Seeing a shader.** `hexc shaders` writes the SPIR-V of each shader that a constant of a package has to a file, `.hex/shaders/game.BLUR.spv` for the constant `game::BLUR`, for the tools that Vulkan has. A program needs none of these files, since its shaders are in it.

## 15. Deferred features

Everything here is either deferred with its direction recorded or deliberately excluded.

| Feature | Status |
| --- | --- |
| Coroutines and evented I/O | Deferred until something needs them. A function that may wait would be compiled to a stackless frame, an immovable object behind a handle, and code that waits would take an `Io` value from its caller, as code that allocates takes an allocator. Nothing else in the language depends on it. Until then, `std` has threads and blocking I/O. |
| Vector registers of RISC-V | Not used yet: each lane of a vector is a number of its own there (11.9.5). They have no fixed size, so a program would say with `--cpu` how large they are at least. |
| Detecting aliasing violations at compile time | Deferred (10.25.4). The rules of 10.21.13 hold without it. It makes the interpreter track a tag for every pointer, whose cost is not measured. |
| A whole-program trap report | A tool could name every trap that a function can reach, for interrupt handlers and control loops. It needs nothing from the language. |
| Checked assembly | Tables of what each instruction reads and writes would let blocks that only compute be safe, one instruction set at a time. |
| A trait for types that give iterators | An `Iterable` with `fn iter(x: &Self): Self::Iter('x)` would let generic code loop over one value more than once. It is an ordinary trait, in `core` or in any library, and `for` would not know of it. |
| Field lists in traits | Excluded (10.12.6). |
| Self-referential data | Excluded (10.9.3); revisited only with a concrete need. |
| Contracts that a tool proves | Not designed. A tool that proves them would be separate from the compiler, and compiling would never depend on it (10.1.6). |
| Device registers as types | Exploratory, for drivers and kernels. `Register(T)`, `ReadOnly(T)`, and `WriteOnly(T)` hold a `T` in device memory that only their own `read(&Self)`, `write(&mut Self, T)`, and `modify` touch, each access being exactly one volatile access of 1, 2, 4, or 8 bytes, with `T: type(Bits)`. A device is a `#[repr(C)]` struct of them, made once by an `unsafe` `mmio::map(Device, address)`, and safe to use from then on. The language would need one rule: no access to memory inside a `Register` is ever made except by those functions, even through a reference that otherwise allows early reads. Until then, 10.21.12 applies. |
| Interrupt handlers and per-CPU data | Exploratory, for kernels. An interrupt handler is a naked function today (14.8.8); an `extern "interrupt" fn` would have the compiler save and restore registers. `#[thread_local]` relies on the operating system’s threads, which a kernel has to provide itself. |
| Hot reload | Exploratory. A long-running program hands its main loop to `live::run`, in `std`, and `hexc dev` builds what changed and swaps the code between two rounds of the loop, when no code of the program runs and nothing is borrowed from its state. It needs no syntax. How values keep their data when their type changes is open; until it is settled, such a change restarts the program. |
| Ray tracing, and constants set as a shader is loaded | Not in the library `gpu` yet. `core::spirv` reaches both (14.9.26). |
| hex-vm, scripts, and mods | hex-vm is to be reworked, and is not a target until then. The language needs nothing special for scripts and mods: a script is ordinary Hexlang compiled for hex-vm, or for WebAssembly. Whether a script shares the memory of the program that runs it is not decided. |
