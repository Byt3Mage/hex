[11.0.1] `core` and `base` are written in Hexlang and come with the compiler. This is the reference for what they hold beyond the traits and builtins that the Hexlang Language Definition describes. The two documents share one numbering: the sections here are 11.1 to 11.17, and a rule named by any other number, such as 10.20.6, is in the Definition. Functions taking a reference first are called with method syntax, so they work on locals through auto-reference.

[11.0.3] **Which library has what.** Lists (section 11.1), `String` (11.2), `format` (11.3.28), `Aligned` (11.4.5), what sorts and searches slices (section 11.11), what searches and splits text (section 11.14), and maps with their hashers (11.6) are in `base`, and so are the cells (section 11.12), `Rc`, and `Arc` (sections 10.19 and 10.24), and arenas. Everything else here is in `core`. `std` names all of `base` as its own (4.1.8), and has files, input, and arguments (section 11.15). `gpu` has shaders (section 11.16), and `math` has vectors, matrices, and functions for graphics and games (section 11.17).

### 11.1 List(T)

[11.1.1] `List(T)` is `ListIn(T, Global)` (10.20.5), a growable array: a struct whose fields only `base` can see, holding where its buffer is, its capacity, its length, and its allocator, which takes no space for `Global`. Dropping it drops the elements in order and frees the buffer.

[11.1.2] `List(T)` implements `Deref` and `DerefMut` with target `[T]`, the elements in use (9.7.10). So indexing, slicing, and the methods of slices, `iter` and `iter_mut` among them, work on a list through its slice, and `&List(T)` coerces to `&[T]` (sections 9.6 to 9.11). A list implements `Clone`, `Eq`, `Ord`, `Hash`, and `Debug` when its elements do, each as the slice of its elements does it, and it is `Send` and `Sync` when its elements and its allocator are. Its debug output is `[1, 2, 3]`.

[11.1.3] `xs.iter()` and `xs.iter_mut()` borrow the elements in order, and `xs.into_iter()` takes the list and moves them out (section 11.7).

| Function | Meaning |
| --- | --- |
| [11.1.4] `List::new(): List(T)` | An empty list, which allocates nothing. |
| [11.1.5] `List::with_capacity(n: usize): List(T)` | Room for exactly `n` elements. |
| [11.1.6] `List::from<N: usize>(a: [T; N]): List(T)` | The elements of an array, with room for exactly them. |
| [11.1.7] `List::filled(n: usize, x: T): List(T)`, where `T: type(Copy)` | `n` copies of `x`, with room for exactly them. |
| [11.1.8] `len(v: &Self): usize`, `capacity(v: &Self): usize`, `is_empty(v: &Self): bool` | The length, the capacity, and whether the length is 0. |
| [11.1.9] `push(v: &mut Self, x: T)`, `pop(v: &mut Self): ?T` | Add at the end; remove from the end, `.none` when empty. |
| [11.1.10] `insert(v: &mut Self, i: usize, x: T)` | Insert at `i`, shifting the rest up. |
| [11.1.11] `remove(v: &mut Self, i: usize): T` | Remove at `i`, shifting the rest down. |
| [11.1.12] `swap_remove(v: &mut Self, i: usize): T` | Remove at `i`, moving the last element into its place. |
| [11.1.13] `truncate(v: &mut Self, n: usize)`, `clear(v: &mut Self)` | Keep the first `n` elements; keep none. |
| [11.1.28] `retain(v: &mut Self, keep: F)`, where `F: type(mut fn(&T): bool)` | Drop each element that `keep` gives `false` for, asked once for each in order, and close the gaps. |
| [11.1.30] `dedup(v: &mut Self)`, where `T: type(Eq)`; `sort_and_dedup(v: &mut Self)`, where `T: type(Ord)` | Drop each element that is equal to the one before it, and close the gaps; sort first. A sorted list keeps one of each. In one that is not sorted, `dedup` leaves equal elements that are apart. |
| [11.1.31] `spare(v: &mut Self): *mut T`, `unsafe set_len(v: &mut Self, n: usize)` | For a system or a C library that fills a list: where the next element would be, with room for `capacity` less `len` of them; and that the first `n` are in use now. |
| [11.1.27] `resize(v: &mut Self, n: usize, x: T)`, where `T: type(Copy)`; `resize_with(v: &mut Self, n: usize, make: F)`, where `F: type(mut fn(): T)` | Make the length `n`: drop the elements from `n` on, or add copies of `x`, or what each call of `make` gives, at the end. |
| [11.1.14] `append(v: &mut Self, other: &mut Self)` | Move every element of `other` to the end, leaving `other` empty. |
| [11.1.15] `extend(v: &mut Self, items: I)`, where `I: type(Iterator(Item = T))` | Add each item of `items` at the end. |
| [11.1.29] `drain(v: &mut Self, r: R): DrainIn('v, T, A)`, where `R: type(core::slice::SliceRange)` | An iterator that moves out the elements in the range `r`. Dropping it drops those that were not asked for and closes the gap; the buffer stays. The list is borrowed until then. When it is leaked, the list keeps only what is before `r`. |
| [11.1.16] `reserve(v: &mut Self, n: usize)` | Make room for `len + n` elements. |
| [11.1.17] `shrink_to_fit(v: &mut Self)` | Make the capacity the length. |
| [11.1.18] `leak(v: Self): &mut 'static [T]`, where `T: type('static)` | The elements in use as a slice, consuming the list and copying nothing. The buffer is never freed (10.6.1), so the allocator is `'static` too. |
| [11.1.26] `freeze(v: Self): &'static [T]`, where `T: type(Sync, 'static)` | The elements in use as a slice, never to be changed or freed. At compile time it keeps the buffer for a constant or a static (10.18.7), which `leak` does not. |
| [11.1.25] `try_push(v: &mut Self, x: T): void!T`, `try_reserve(v: &mut Self, n: usize): void!AllocError` | `push` and `reserve` that fail instead of trapping when there is no memory (10.20.6). |

- [11.1.19] **Bounds:** `insert` with `i` outside `0..=len`, `remove` and `swap_remove` with `i` outside `0..len`, and `drain` with a range that is not inside the list, trap with code 3. `truncate(n)` does nothing when `n >= len`.
- [11.1.20] **Growth:** when a list needs room, its new capacity is the largest of twice the old capacity, the length needed, 4, and as many as 16 bytes hold. Growing allocates a new buffer and moves the elements into it.
- [11.1.21] **Empty buffers** are at a non-null address and allocate nothing, so a slice made from one has a valid address, and every index into it is out of bounds. A list of a type that takes no memory never has a buffer, and its capacity counts as any other’s.
- [11.1.22] **Element references.** `&v[i]` and `&v[a..b]` point into the current buffer. They borrow `v`, so the list cannot grow, shrink, or move while they live (10.11.6).
- [11.1.23] **Removed elements** are moved out of their slots. No reference into the list can be live across a removal, since removing borrows the list mutably.
- [11.1.24] **Pools** with stable handles are library code built on `List`, not part of `base`.

### 11.2 String and str

[11.2.1] `String` and `str` are UTF-8 text. `String` is `StringIn(Global)`, and `StringIn(A)` is a struct in `base` holding a `ListIn(u8, A)` whose fields only `base` can see. `&str` has the representation of `&[u8]`, but each is a distinct nominal type, so the UTF-8 invariant cannot be broken from outside. `String` implements `Deref` with target `str`, and no `DerefMut`. The operators of `String` compare it with another `String` only, so text is compared as `s.as_str() == "a"`.

| Function | Meaning |
| --- | --- |
| [11.2.2] `String::new(): String`, `String::with_capacity(n: usize): String`, `String::from(s: &str): String`, `StringIn::new_in(a: A): StringIn(A)` | An empty string; an empty string with room for `n` bytes; a copy of `s`; an empty string whose memory is from `a`. |
| [11.2.3] `String::from_utf8(b: List(u8)): String!List(u8)`, `unsafe String::from_utf8_unchecked(b: List(u8)): String` | The bytes as a string, without a copy, or the bytes again when they are not valid UTF-8; the same without the check. |
| [11.2.4] `len(s: &Self): usize`, `is_empty(s: &Self): bool`, `capacity(s: &Self): usize` | The length in bytes; whether that is 0; how many bytes there is room for. |
| [11.2.5] `as_str(s: &Self): &str`, `as_bytes(s: &Self): &[u8]` | Views; `&String` also coerces to `&str`. |
| [11.2.6] `into_bytes(s: Self): List(u8)` | The bytes, consuming the string. |
| [11.2.7] `push(s: &mut Self, c: char)`, `push_str(s: &mut Self, t: &str)`, `pop(s: &mut Self): ?char` | Append, encoding as UTF-8; take the last character. |
| [11.2.8] `clear(s: &mut Self)`, `truncate(s: &mut Self, n: usize)` | Keep no bytes; keep the first `n` bytes. |
| [11.2.18] `reserve(s: &mut Self, n: usize)`, `try_reserve(s: &mut Self, n: usize): void!AllocError`, `shrink_to_fit(s: &mut Self)` | As the functions of `List` with these names, in bytes. |
| [11.2.17] `freeze(s: Self): &'static str` | The text, never to be changed or freed, as `List::freeze` gives it. |
| [11.2.19] `base::string::join(parts: &[&str], between: &str): String` | The parts, with `between` between one and the next. |
| [11.2.20] `base::string::replace(s: &str, from: &str, to: &str): String` | `s` with `to` in place of each `from`, looked for from the start. An empty `from` panics. |
| [11.2.9] `str::len(s: &Self): usize`, `str::is_empty(s: &Self): bool`, `str::as_bytes(s: &Self): &[u8]` | The length in bytes; whether that is 0; the bytes. |
| [11.2.10] `str::from_utf8(b: &[u8]): ?&str` | The bytes as text, or `.none` when they are not valid UTF-8. |
| [11.2.11] `str::chars(s: &Self): Chars` | An iterator over the characters, in order (section 11.7). What else text can do is in section 11.14. |

- [11.2.12] **Valid UTF-8** has no overlong forms, no surrogates and nothing past U+10FFFF.
- [11.2.13] **Converting to bytes is free;** converting from bytes validates. Safe code can never obtain a `&mut [u8]` over a string's bytes.
- [11.2.14] `String::truncate` traps with code 4 when `n` is not on a character boundary; slicing a `&str` off a character boundary traps with code 4.
- [11.2.15] A `&str` taken from a `String` borrows it, so the string cannot change while the `&str` lives.
- [11.2.16] String literals are `&str` in static data.

### 11.3 Formatting

[11.3.1] The macro `@fmt` takes a **format string**: a string literal, written directly as its only argument, whose braces hold expressions. It writes nothing itself. It gives a value that implements `Format` and shows the text.

```
print(@fmt("{p.name} has {(hp * 100) / max}% health\n"));
try write(&mut uart, @fmt("{x:>8.3} {id:#x} {state:?}\n"));
s: String = format(@fmt("{a + b} items"));
```

- [11.3.2] **Pieces.** A format string is text and pieces, `{expr}` or `{expr:spec}`, where `expr` is any expression. `{{` and `}}` stand for one brace; any other `}` outside a piece is an error. A piece cannot contain `"` or `\`; a value that needs them is computed in a variable first. The spec starts at the first `:` that is not inside parentheses, brackets or braces and not half of `::`.
- [11.3.3] **Checking and evaluation.** The format string is checked when compiling, and errors point inside it. Each piece's expression is evaluated once, left to right, where the `@fmt` is written, and borrowed as `&expr`. So a temporary among them ends with the statement (10.2.6).
- [11.3.4] **Using it.** `write` and `format` (11.3.28) and `print` (11.3.27) are ordinary functions that take any value whose type implements `Format`, so plain text needs no `@fmt`: `print("ready\n")`.

A spec is `[[fill]align][+][#][0][width][.precision][kind]`, with `width` and `precision` written in decimal:

| Part | Meaning |
| --- | --- |
| [11.3.5] `fill` | The character that pads to `width`, a space when not given. It needs an `align` after it. |
| [11.3.6] `align` | `<` left, `^` centre, `>` right. Numbers default to right and everything else to left. |
| [11.3.7] `+` | Numbers show a sign when not negative too. |
| [11.3.8] `#` | `0x`, `0b` and `0o` before `x` and `X`, `b` and `o`. |
| [11.3.9] `0` | Numbers pad with zeros after the sign and prefix; `fill` and `align` are ignored. |
| [11.3.10] `width` | The fewest characters (Unicode scalar values) the piece takes, at most 65535. |
| [11.3.11] `precision` | Digits after the decimal point of a float, at most 65535. Other built-in types ignore it. |
| [11.3.12] `kind` | None: the value's `Format`. `?`: its `Debug`. `x`, `X`, `b`, `o`: lower and upper hexadecimal, binary and octal, for types implementing `Int`. `e`: exponent form, for types implementing `Float`. |

[11.3.13] A negative integer in `x`, `X`, `b` or `o` shows its two's complement at its type's width, so `{(-1 as i8):x}` is `ff`.

[11.3.14] **The `Format` trait.** A type implements `Format` to choose how `{x}` shows it.

```
pub trait Format { fn fmt(x: &Self, out: &mut Formatter, spec: &FormatSpec): void!WriteError; }
pub struct FormatSpec {
    pub fill: char, pub align: Align, pub width: usize, pub precision: ?usize,
    pub plus: bool, pub alternate: bool, pub zero: bool, pub kind: FormatKind,
}
pub union Align { default, left, center, right }
pub union FormatKind { display, debug, lower_hex, upper_hex, binary, octal, exponent }
```

- [11.3.15] **Built-in implementations:** every integer type; `f32` and `f64`, as the shortest text that reads back as the same value (`1.5`, `2`, `-0`, `inf`, `NaN`), or with `precision` digits after the point; `bool` (`true` or `false`), `char`, `str` and `String` (the text itself); and `&T` and `&mut T` as what they refer to.
- [11.3.29] **Reading a spec.** `FormatSpec::parse(s: &str): FormatSpec!SpecError` reads what goes after the `:` in `{x:s}`. The error has `at`, the byte where something is wrong, and `what`, which says so.
- [11.3.16] **`Int` and `Float`** are core traits the compiler implements for the integer and the float primitives. Neither can be implemented.
- [11.3.17] **`Formatter`** is what `fmt` and `debug` write to. It holds the writer, as a `&mut any(Write)`, so no impl depends on which writer it is, and how deep the debug output is (11.3.25). Each of its methods returns a `void!WriteError`. `write_str(f: &mut Self, s: &str)` and `write_char(f: &mut Self, c: char)` add text. `value(f: &mut Self, x: &T, spec: FormatSpec)` with `T: type(Format)` shows a value with the spec applied; `radix` does the same for `x`, `X`, `b` and `o` with `T: type(Int, Format)`, `exponent` for `e` with `T: type(Float, Format)`, and `debug` for `?` with `T: type(Debug)`.
- [11.3.18] **Padding.** The numbers apply the whole spec in their own `fmt`. For every other type, `value` and `debug` first write to a writer that only counts characters, and then pad to `width`, so an implementation never handles `fill`, `align` or `width` itself.
- [11.3.19] **`fmt` is a macro** of `core` (section 7.10), so nothing else in the language knows of formatting. It gives an `Args(T)`, which implements `Format`. It holds a tuple of the `&expr` of each piece, so each is computed once, where the format string is, and a closure with no captures that makes one call for each run of text and each piece, in order.

[11.3.28] **Writers.** A type that text can be written to implements `Write`:

```
pub trait Write { fn write_str(w: &mut Self, s: &str): void!WriteError; }
pub struct WriteError {}

pub fn write<A: type(Format)>(w: &mut any(Write), value: A): void!WriteError { … }
pub fn format<A: type(Format)>(value: A): String { … }
```

`write`, in `core`, shows a value on a writer. `format`, in `base`, shows it on a new `String`, and traps with code 5 when there is no memory, or when a `Format` of the program’s own gives an error. `String` implements `Write`, so `write(&mut text, value)` appends to one and gives the error back instead. A `WriteError` says only that writing failed, since every writer behind an `any(Write)` has the same error type; a writer that knows more, such as the error code of a file, keeps it.

[11.3.20] **The `Debug` trait.** `{x:?}` calls the `Debug` impl of the type of `x`, and is an error when it has none. An impl writes its parts with `Formatter::debug_part(f: &mut Self, x: &T)`, for `T: type(Debug)`, which keeps the depth count that ends a cycle. A named type usually derives it (section 6.7):

```
@derive([debug])
struct Player { id: u32, health: f32 }
```

`core` implements `Debug` for its own types and the built-in ones, `base` does for its own, and the compiler supplies it for the types no impl can name (6.5.12). They, and derived impls, show:

- [11.3.21] integers, floats and `bool` as with `Format`; a `char` quoted as `'c'` and a `str` or `String` as `"text"`, with `\n`, `\r`, `\t`, `\\`, the quote that encloses it (`\'` in a `char`, `\"` in a `str`; the other quote is written as it is), and `\u{…}` for other control characters (U+0000 to U+001F and U+007F to U+009F);
- [11.3.22] a struct as `Name { a: 1, b: 2 }`, a tuple as `.{ 1, true }`, a closure as `<closure>`;
- [11.3.23] a union as written in source, with its one active field: `Name { variant: payload }`, or `Name::variant` for a `void` variant, and `.{ variant: payload }` or `.variant` for an anonymous union. A value an open union does not list (5.3.8) is `Name(number)`. The payload is shown through a reference to it;
- [11.3.24] an array, slice or `List` as `[1, 2, 3]`, and an optional as `.none` or its value;
- [11.3.25] a reference as what it refers to, with `...` past 16 references deep, so a cycle ends;
- [11.3.26] a raw pointer as `<raw>`, and a function value as `<fn>`. A trait object that lists `Debug` shows the value it holds.

[11.3.27] **Printing.** `core` has no output of its own. `std` has four functions that write a value, and none runs at compile time: `print(value)` writes to the standard output, and `println(value)` writes the end of a line after it. `eprint(value)` and `eprintln(value)` do the same to the standard error stream. The first two trap with code 6 when they cannot write, and the other two do nothing then. Compile-time code shows text with `note` (7.7.43), whose notes the compiler keeps with the result, so that a build that reuses the result shows them again.

### 11.4 Other functions

| Function | Meaning |
| --- | --- |
| [11.4.1] `len(s: &[T]): usize` | The length of a slice. |
| [11.4.6] `as_ptr(s: &[T]): *T`, `as_mut_ptr(s: &mut [T]): *mut T` | The address of the first element, or an aligned, dangling pointer for an empty slice. |
| [11.4.9] `get(s: &[T], i: I): ?&T`, `get_mut(s: &mut [T], i: I): ?&mut T`, where `I: type(Int)` | `&s[i]` and `&mut s[i]`, or `.none` where that would trap. |
| [11.4.10] `slice(s: &[T], r: R): ?&[T]`, `slice_mut(s: &mut [T], r: R): ?&mut [T]`, where `R: type(core::slice::SliceRange)` | `&s[r]` and `&mut s[r]` for a range `r` of any integer type, or `.none` where that would trap. Every type of range (11.4.4) is a `SliceRange`, a `RangeFull` among them. |
| [11.4.7] `copy_from(dst: &mut [T], src: &[T])`, where `T: type(Copy)` | Copies the elements of `src` over those of `dst`. Lengths that differ trap with code 3. |
| [11.4.8] `copy_within(s: &mut [T], from: Range(usize), to: usize)`, where `T: type(Copy)` | Copies the elements of `s[from]` over those that start at `to`, as one copy, so the two may overlap. Either range out of bounds traps with code 3. |
| [11.4.2] `char::from_u32(c: u32): ?char` | The character, or `.none` above `0x10FFFF` or for a surrogate. |
| [11.4.3] `f32::to_bits(x: f32): u32`, `f64::to_bits(x: f64): u64` | The IEEE 754 bits. |
| [11.4.4] `Range(T) { start, end }`, `RangeInclusive(T)`, `RangeFrom(T) { start }`, `RangeTo(T) { end }`, `RangeToInclusive(T)`, `RangeFull` | The values of `a..b`, `a..=b`, `a..`, `..b`, `..=b` and `..`, with `pub` fields. `a..+n` is a `Range(T)` and `a..+=n` a `RangeInclusive(T)`. |
| [11.4.5] `Aligned(T, N)`, in `base` | A T stored with alignment N: #[repr(align(N))] pub struct Aligned(T: type, N: usize) { pub value: T }, implementing Deref and DerefMut to T. It aligns locals, fields, statics, and elements, as in mut buf: Aligned([u8; 4096], 64) = .{ value: [0 ** 4096] };. A local aligned beyond the target’s stack alignment makes its function realign its frame. |

### 11.5 How core is built

[11.5.8] **What is in `core`.** `core` holds an item only when the language names it, as it names `Option`, `Iterator`, and `Tokens`; when no other package may write it, as the methods of built-in types (6.2.5) and the default methods of a core trait; or when it needs an operation that the compiler supplies (4.6.4). Everything else is in a library. So a library can do all that `base` and `std` do, and replace either.

[11.5.1] **Modules.** `core` is a package like any other (section 4.1): `core.hxl` and one module per area beside it in `core/`, such as `cmp`, `hash`, `ops`, `text`, `format`, and `mem`. The root binds its modules and the names of the prelude (section 4.5), and nothing else. Every other public item is reached by its path, such as `core::ptr::read`, so two modules may use one name, as `core::target::has` and the prelude's `has` do. A module of `core` sees the prelude as other packages do, and names the rest of `core` with `use`. In diagnostics and canonical names (12.3.1), an item of the prelude is written by its name alone, and any other item of `core` by its path.

The containers of `base` are written in Hexlang over their allocator (section 10.20), `unsafe` code (section 10.21), and a few primitives of `core`, all of them public:

- [11.5.2] buffers are raw memory from the container’s allocator, holding `Uninit(T)` elements (10.21.11), and an empty buffer allocates nothing;
- [11.5.3] `core::ptr::read` and `write` (10.21.6) move values out of and into buffer slots, `ptr::copy` shifts elements within a buffer, `ptr::copy_nonoverlapping` moves them to another, and `get_unchecked(s, i)` and `get_unchecked_mut(s, i)` give `&s[i]` and `&mut s[i]` without the bounds check, for an index the caller has already checked;
- [11.5.5] `bitcast` (10.17.15) reinterprets bytes, inside `unsafe` where the two types are not both `Bits`, such as `&str` and `&[u8]` or `char` and `u32`;
- [11.5.6] `core::trap` has `out_of_bounds()`, `char_boundary()`, `out_of_memory()`, and `overflow()`, which trap with codes 3, 4, 5, and 1. They are safe, since they only end the program. A library calls one when it finds what that check of the language would (12.1.1), and `@panic` for everything else.

[11.5.7] Everything else is Hexlang: lengths and capacities are field reads, `str::as_bytes` and `f32::to_bits` are bitcasts, `char::from_u32` is a range check and then a bitcast, and `replace` and `swap` are reads and writes. They are small enough for a back end to inline.

### 11.6 Maps and hashing

[11.6.1] `Map(K, V)` is `MapIn(K, V, DefaultHasher, Global)` (10.20.5), in `base`. A `MapIn(K, V, S, A)` maps keys to values, hashing keys with the hashers its builder `S` makes, in memory from its allocator `A`. It implements `Default` (an empty map) and `Debug` (`{key: value, ...}`), and its methods need `K: type(Eq, Hash)` and `S: type(BuildHasher)`.

| Function | Meaning |
| --- | --- |
| [11.6.2] `Map::new(): Self`, `MapIn::with_hasher_in(builder: S, a: A): Self` | An empty map, which allocates nothing; one whose hashers `builder` makes and whose memory comes from `a`. |
| [11.6.3] `with_capacity(n: usize): Self` | Room for `n` entries before it grows. |
| [11.6.4] `len(m: &Self): usize`, `is_empty(m: &Self): bool` | The number of entries, and whether it is 0. |
| [11.6.5] `insert(m: &mut Self, key: K, value: V): ?V` | Puts `value` under `key`, giving the value replaced, or `.none` for a new key. A key already present stays; the new one is dropped. |
| [11.6.6] `get(m: &Self, key: &K): ?&'m V`, `get_mut(m: &mut Self, key: &K): ?&mut 'm V` | The value under `key`, or `.none`. |
| [11.6.7] `contains(m: &Self, key: &K): bool` | Whether `key` has a value. |
| [11.6.8] `remove(m: &mut Self, key: &K): ?V` | Takes the entry out, giving its value, or `.none`. |
| [11.6.9] `clear(m: &mut Self)` | Removes every entry, keeping the room. |
| [11.6.18] `freeze(m: Self): &'static Self`, where `Self: type(Sync, 'static)` | The map, never to be changed or freed, as `List::freeze` gives it. |
| [11.6.10] `iter(m: &Self)`, `iter_mut(m: &mut Self)` | Iterators over the entries, in no particular order, giving `struct { &K, &V }` and `struct { &K, &mut V }`, so a loop is `for .{ k, x } in m.iter()` (section 11.7). |
| [11.6.11] `keys(m: &Self), values(m: &Self)` | Iterators over the keys and over the values, as `iter` walks the entries, giving `&K` and `&V` (`MapKeys(K, V)` and `MapValues(K, V)`). |

- [11.6.12] **Indexing:** `m[&key]` is the value under `key`, a place (section 9.7), and panics when there is none. It never inserts; `insert` does.
- [11.6.13] **Lookups take `&K`.** For text keys, `Map(String, V)` owns its keys, and `Map(&str, V)` borrows them for as long as the map lives.
- [11.6.14] **Representation:** open addressing with linear probing over three buffers, of hashes, keys and values, whose length is a power of two, or 0 before the first insert. At most three quarters of the slots are used, and growing doubles them (8 at first). Removal shifts later entries back, so no slot is marked deleted.
- [11.6.15] **References into a map** behave as references into a `List` (section 11.1): they borrow the map, so it cannot change while they live.
- [11.6.16] **Order** is unspecified, but the same on every run and at compile time, since `DefaultHasher` has no seed.

[11.6.17] **Hashing.** `Hash` and `Hasher` are in `core`, and the builders and hashers here in `base`. `Hasher` has `write(h: &mut Self, x: u64)`, `finish(h: &Self): u64`, and `write_bytes(h: &mut Self, b: &[u8])`, which writes the length, then the bytes eight at a time, little endian. `BuildHasher` has `const Hasher: type(Hasher)`, `new(): Self` and `build(b: &Self): Self::Hasher`. A builder with a seed keeps it as a field. `DefaultHasher` builds `FxHasher`s: FxHash's rotate, xor and multiply per word, then murmur3's 64-bit finishing mix. A type that implements `Eq` itself must write in its `Hash` only what its `Eq` compares, so equal keys hash alike.

### 11.7 Iteration

```
pub trait Iterator { const Item: type; fn next(it: &mut Self): ?Self::Item; }
```

[11.7.1] An iterator is an ordinary value that holds its position. `next` gives the next item, or `.none` once there are no more. core's iterators keep giving `.none` after that; for a user's iterator, what comes after the first `.none` is up to it. Any type may implement `Iterator`, and `for` (9.11.5) treats it as it treats core's.

| Where it comes from | Iterator | Items |
| --- | --- | --- |
| [11.7.2] a range of an integer type or `char` | `Range(T)`, `RangeInclusive(T)`, and `RangeFrom(T)` themselves | `T`, counting up |
| [11.7.3] `into_iter()` on a `[T; N]` | `ArrayIter(T, N)` | `T`, moved out in order |
| [11.7.4] `into_iter()` on a `ListIn(T, A)` | `ListIterIn(T, A)`, which is `ListIter(T)` for `Global` | `T`, moved out in order |
| [11.7.5] `iter()` and `iter_mut()` on a `[T]`, and so on arrays and lists | `SliceIter(T)`, `SliceIterMut(T)` | `&T` and `&mut T`, in order |
| [11.7.6] `iter()` and `iter_mut()` on a map | `MapIter(K, V)`, `MapIterMut(K, V)` | `struct { &K, &V }` and `struct { &K, &mut V }`, in the map's order |
| [11.7.7] `chars()` on a `str` | `Chars` | `char`, in order |

[11.7.8] `core` implements `Iterator` for a `&mut` to any iterator, which advances the iterator it refers to. `String` has no iteration of its own: `s.chars()` and `s.as_bytes().iter()` iterate its characters and its bytes.

[11.7.9] **Ranges.** A range counts up from its start. `Range` stops before its end and is empty when `start >= end`. `RangeInclusive` stops at its end without stepping past it, so a range ending at a type's largest value works, and is empty when `start > end`. `RangeFrom` has no end: it traps with code 1 where it reaches the type's last value. A `char` range skips the surrogates U+D800 to U+DFFF, and the last `char` is U+10FFFF. Ranges are `Copy`, so looping over one held in a variable leaves the variable as it was. The counting comes from `Step`, a trait private to `core`, implemented in `core` for the integer types and `char`, so ranges of other types are not iterators.

[11.7.10] **Borrowed iteration.** The iterators over slices and maps borrow what they walk, so a loop over `v.iter()` or `v.iter_mut()` cannot push to `v`, remove from it, or change a map’s entries while it runs (10.11.6).

[11.7.11] **Moving out.** `ArrayIter` and `ListIter` move each element out as they give it (`read`, section 11.5). A loop that breaks early leaves the rest in the iterator, which drops them when it is dropped.

[11.7.12] **Cost.** Every `next` above except `MapIter`'s, `MapIterMut`'s and `Chars`'s, which loop or decode, is small enough for a back end to inline. The slice iterators read with `get_unchecked` after their own length test. So `for` over a range or a slice compiles to a counter, a test and a step, as the same loop written with `while` does.

**Adapters.** `Iterator` has default methods that build one iterator from another. Each takes the iterator by value and gives a struct of `core` that holds it, plus the closure where there is one, and implements `Iterator`:

| Method | Gives | Items |
| --- | --- | --- |
| [11.7.13] `map(f)` | `Mapped(I, F)` | `f(x)` for each item `x` |
| [11.7.14] `filter(keep)` | `Filtered(I, P)` | the items for which `keep(&x)` is true |
| [11.7.15] `filter_map(f)` | `FilterMapped(I, F, B)` | the success values of `f(x)`, for an `f` that gives a `?B` |
| [11.7.16] `enumerate()` | `Enumerated(I)` | `struct { usize, I::Item }`, counting from 0 |
| [11.7.17] `zip(other)` | `Zipped(I, J)` | `struct { I::Item, J::Item }`, until either ends |
| [11.7.25] `chain(other)` | `Chained(I, J)` | the items, then `other`'s, which must be of the same type (`where J::Item == Self::Item`) |
| [11.7.18] `take(n)` | `Taken(I)` | the first `n` items |
| [11.7.19] `skip(n)` | `Skipped(I)` | the items after the first `n` |
| [11.7.20] `take_while(keep)` | `TakenWhile(I, P)` | the items before the first for which `keep(&x)` is false |
| [11.7.21] `skip_while(drop)` | `SkippedWhile(I, P)` | the items from the first for which `drop(&x)` is false |

[11.7.22] An adapter does nothing until it is iterated, and its `next` asks the iterator it holds for as many items as it needs. A test such as `keep` gets each item behind `&`, since the item may be a value that moves; `filter(|x| *x > 2)`.

[11.7.23] **Consumers.** Other default methods run the iterator to the end, or to the first item that decides the answer: `count()`, `last()`, `nth(n)`, `fold(init, f)`, `reduce(f)`, `for_each(f)`, `any(test)`, `all(test)`, `find(test)`, `position(test)`, `min()`, `max()`, `min_by(cmp)`, `max_by(cmp)`, `sum()`, and `collect()`. `min_by` gives the first item that `cmp` orders before or equal to every other, and `max_by` the last that it orders after or equal to every other, so `xs.into_iter().max_by(|a, b| a.cmp(b))` is the largest. `min` and `max` do the same with the items' own order, and need `where Self::Item: type(Ord)` (section 7.4), so `xs.iter().max()` is the largest element of a slice. `sum` adds the items to `S::default()` with `+`, for an `S: type(Default, Add(Self::Item, Output = S))`, so `total: i32 = xs.iter().map(|x| *x).sum();` sums a slice, a type of your own that has both can be summed too, and an integer sum traps on overflow as `+` does. `collect` builds a container through `Collect(T)`, which `List(T)` implements by pushing, `String` for `char` by pushing, and a map for `struct { K, V }` by inserting, so a later value of a key replaces an earlier one. The types of `sum` and `collect` come from where they are used: `v: List(i32) = it.collect();`.

```
pub trait Collect(T: type) is type(Default) { fn add(c: &mut Self, x: T); }
```

### 11.8 Numeric operations

[11.8.1] These are methods of `core`, but for the constants of 11.8.12 and 11.8.21 and the functions of 11.8.13, 11.8.19, and 11.8.20, and none but `parse_radix` traps. Each compiles to the processor’s instruction where the target has one, and to a Hexlang implementation elsewhere (14.3); the result is the same either way.

| Method | On | Result |
| --- | --- | --- |
| [11.8.12] `BITS`, `MIN`, `MAX`, `ONE` | every integer type | constants: the width, as `u32`, the least and the largest value, and 1 |
| [11.8.21] `INFINITY`, `NAN` | `f32`, `f64` | constants: the infinity above 0, and a number that is none |
| [11.8.2] `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros` | every integer type | the count, as `u32`, over the type’s width |
| [11.8.3] `swap_bytes` | integer types whose width is a whole number of bytes | the bytes in reverse order |
| [11.8.4] `reverse_bits` | every integer type | the bits in reverse order |
| [11.8.5] `rotate_left(n: u32)`, `rotate_right(n: u32)` | every integer type | the bits rotated by `n` modulo the width |
| [11.8.6] `overflowing_add`, `overflowing_sub`, `overflowing_mul` | every integer type | `struct { T, bool }`: the wrapped result, and whether it overflowed |
| [11.8.7] `widening_mul` | unsigned integer types | `struct { T, T }`: the low and high halves of the full product |
| [11.8.13] `core::num::cast(x: T): U` | every two integer types | `x as U` (9.5.2), for generic code, where `T` or `U` is known only as an `Int` |
| [11.8.14] `checked_cast<U>(x: T): ?U` | every two integer types | `x` as a `U`, or `.none` when `U` has no such value |
| [11.8.19] `core::num::narrow<P>(x: P::Base): ?P` | every pattern type `P` | `x` as a `P`, or `.none` when it is not in the set (5.10.12). `P` is left out where the result tells it, as in `p: ?Percent = narrow(x);` |
| [11.8.20] `core::num::narrow_unchecked<P>(x: P::Base): P` | every pattern type `P` | Unsafe. `x` as a `P`, which it must be: any other value is undefined behaviour |
| [11.8.15] `min`, `max` | every integer type | the lesser and the greater of two values |
| [11.8.16] `T::parse(s: &str): ?T` | every integer type | the number in `s`, or `.none` when that is not all of `s` or `T` has no such value: decimal digits, after a `+` or, for a signed type, a `-` when there is one |
| [11.8.18] `T::parse_radix(s: &str, radix: u32): ?T` | every integer type | the same with digits of a radix from 2 to 36, where the letters of either size are the digits from 10 on. Any other radix panics |
| [11.8.17] `T::parse(s: &str): ?T` | `f32`, `f64` | the value nearest to the number in `s`, and of two that are as near, the even one: digits with at most one point among them or at an end, after a sign and before an `e` with a power of ten when there are any; or `inf`, with a sign or without, or `NaN`. It is `.none` when that is not all of `s`, and when the number is too large for `T`. One that is too small is 0 |
| [11.8.8] `abs`, `sqrt`, `floor`, `ceil`, `round`, `trunc` | `f32`, `f64` | IEEE 754 results; `sqrt` of a negative number is NaN, and `round` rounds half away from zero |
| [11.8.9] `min`, `max`, `copysign` | `f32`, `f64` | IEEE 754 `minimumNumber` and `maximumNumber`, and the magnitude of the first with the sign of the second |
| [11.8.10] `mul_add(a, b)` | `f32`, `f64` | `(x * a) + b` with one rounding. Without an instruction for it, it takes several times as long as the two operators |

[11.8.11] Other mathematical functions, such as `sin`, `exp`, and `ln`, are ordinary Hexlang functions in the library `math` (11.17.2).

### 11.9 Vector operations

[11.9.1] **Methods of numbers.** A `simd(T, N)` has these methods of section 11.8, each of which does the same to every lane: `min` and `max`; for floats `abs`, `sqrt`, `floor`, `ceil`, `round`, `trunc`, `copysign`, and `mul_add`; and for integers `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros`, `swap_bytes`, `reverse_bits`, `rotate_left`, and `rotate_right`. A count is a lane of the type `T` here, and not a `u32`, so that it takes no more room, and what a lane is rotated by is a lane of another vector, as in `v.rotate_left(splat(7))`. Where the processors that the program is built for have no instruction for `mul_add`, it takes many times as long as the two operators.

| Function | Meaning |
| --- | --- |
| [11.9.2] `V::load(s: &[T]): V`, `store(v: V, to: &mut [T])` | Read a vector from the first `N` elements of `s`, or write one to those of `to`, at any address. Either traps when there are fewer. |
| [11.9.11] `V::load_partial(s: &[T]): V`, `store_partial(v: V, to: &mut [T])` | The same with fewer elements where there are no more. The lanes that are left are 0, or are not written. They are for the end of a loop, since they take several times as long. |
| [11.9.12] `V::from_array(a: [T; N]): V`, `to_array(v: V): [T; N]` | A vector as an array, and back. |
| [11.9.6] `reduce(v: V, comptime how: Reduce): T` | All lanes as one value. `how` is `.add`, `.mul`, `.wrapping_add`, `.wrapping_mul`, `.min`, `.max`, or, for integers, `.bit_and`, `.bit_or`, or `.bit_xor`. First each lane of the first half and its like in the second half become one, and so on until one is left, so floats give the same on every processor. `.add` and `.mul` are checked as `+` and `*` are. |
| [11.9.14] `shuffle(v: V, comptime from: [usize; M]): simd(T, M)`, `shuffle_with(v: V, w: V, comptime from: [usize; M]): simd(T, M)` | The lanes of `v` with these indexes, in this order, as in `v.shuffle([3, 2, 1, 0])`; or those of `v` followed by those of `w`, whose indexes start at `N`. There may be more or fewer than `v` has. An index out of range is a compile error. |
| [11.9.4] `lookup(v: V, from: simd(I, M)): simd(T, M)` | `v` as a table: lane `i` is `v[from[i]]`, or 0 where `from[i]` is not below `N`. `I` is any integer type of a lane. It is fast where the lanes of both are as large and `v` has at most 64 bytes, on arm64, and on x86-64 with `ssse3`, which a program has with `--cpu x86-64-v2`. Elsewhere it goes through memory. |
| [11.9.3] `V::gather(s: &[T], from: simd(usize, N)): V`, `scatter(v: V, s: &mut [T], to: simd(usize, N), mask: Mask(T, N))` | Read lane `i` from `s[from[i]]`; or write it to `s[to[i]]` where the mask is true, and of two lanes for one element the later stays. An index out of range traps, but one where the mask is false may be any. |

[11.9.8] **Masks.** For a `Mask(T, N)`, `select(m, yes: simd(T, N), no: simd(T, N)): simd(T, N)` gives each lane of `yes` where the mask is true and of `no` where it is not. `any(m): bool` and `all(m): bool` tell whether some lane is true, or every one. `cast<U>(m): Mask(U, N)` gives the same mask for lanes of another type, and takes no instruction when that is as large. `to_bitmask(m): Bitmask(N)` gives an unsigned integer of `N` bits whose bit `i` is lane `i`, as a `u8` for 8 lanes, and `Mask(T, N)::from_bitmask(bits)` is its inverse.

[11.9.9] **How many lanes.** `core::vector::lanes(T): usize` is how many lanes of `T` the widest registers hold that every processor has which the program is built for, so `simd(f32, lanes(f32))` fits them. Where these have no registers for vectors, it is what 16 bytes hold.

```
use core::vector::lanes;

const Wide: type = simd(f32, lanes(f32));

fn clear_negative(items: &mut [f32]) {
    mut rest := items;
    while rest.len() >= lanes(f32) {
        v := Wide::load(rest);
        (v < splat(0.0)).select(splat(0.0), v).store(rest);
        rest = &mut rest[lanes(f32)..];
    }
    v := Wide::load_partial(rest);
    (v < splat(0.0)).select(splat(0.0), v).store_partial(rest);
}
```

[11.9.10] **Fast loops.** A loop that takes the slice apart, as the one above does, has one check for each vector. One that counts an index and loads from `&s[i..]` has two or three.

[11.9.5] **Lowering.** Each vector is held in the widest registers that the features of the code provide (14.1.4). A larger one is split across several, so a `simd(f32, 16)` built for SSE is four registers; in a function marked `#[target_feature(avx2)]` the same type uses those of AVX2. On x86-64, registers of 64 bytes need `avx512f`, `avx512bw`, `avx512dq`, and `avx512vl`, and those of 32 need `avx2`. On `riscv64` and the 32-bit processors each lane is a number of its own. A vector that is larger than the registers of every processor which the program is built for is passed in memory to a function that is not inlined.

[11.9.7] **Not provided.** Vectors whose length is chosen at run time, as on SVE and RVV, are not part of the language, and automatic vectorization of scalar loops is an optimization, never a guarantee.

### 11.11 Sorting and searching

[11.11.1] The trait `base::slice::Slice` gives these to every slice of a `T`, and so to arrays and lists. A file that calls them names the trait with `use`. None of them allocates.

| Function | Meaning |
| --- | --- |
| [11.11.2] `sort(s: &mut Self)`, where `T: type(Ord)`; `sort_by(s: &mut Self, cmp: C)`, where `C: type(mut fn(&T, &T): Ordering)` | Sorts the elements, the least first, in the order of `Ord` or of `cmp`. Elements that are equal may change places. It takes about `n * log(n)` comparisons at most, and one pass for a slice that is sorted or the wrong way around. When `cmp` is no order, the elements end in any order, each still there once. |
| [11.11.3] `search(s: &Self, x: &T): usize!usize`, where `T: type(Ord)`; `search_by(s: &Self, cmp: C): usize!usize`, where `C: type(mut fn(&T): Ordering)` | Where an element is in a sorted slice that is equal to `x`, or that `cmp` says is `.equal`. The error is where it would go. Of several, it may be any. |
| [11.11.4] `contains(s: &Self, x: &T): bool`, where `T: type(Eq)` | Whether an element is equal to `x`. |
| [11.11.5] `swap(s: &mut Self, i: I, j: J)`, where `I: type(Int)` and `J: type(Int)` | Swaps two elements. An index out of bounds traps with code 3. |
| [11.11.6] `reverse(s: &mut Self)` | Puts the elements in reverse order. |
| [11.11.7] `fill(s: &mut Self, x: T)`, where `T: type(Copy)` | Makes every element `x`. |

### 11.12 Cells

[11.12.1] The module `base::cell` has the types of 10.19.2 and 10.19.8, and names `UnsafeCell` too. Each has `new`, which `OnceCell` calls without a value, `get_mut(c: &mut Self)` for the value where nothing else reaches it, and `into_inner(c: Self)`. A `Cell`, a `RefCell`, and an `OnceCell` implement `Default`, and `Debug` when the value does; for a `Cell`, the value must be `Copy` too.

| Function | Meaning |
| --- | --- |
| [11.12.2] `Cell::get(c: &Self): T`, where `T: type(Copy)`; `Cell::take(c: &Self): T`, where `T: type(Default)` | A copy of the value; the value itself, leaving the default. |
| [11.12.3] `Cell::set(c: &Self, x: T)`, `Cell::replace(c: &Self, x: T): T` | Put in `x`, and drop the value before or give it. |
| [11.12.4] `RefCell::borrow(c: &Self): Ref('c, T)`, `RefCell::borrow_mut(c: &Self): RefMut('c, T)` | A guard that derefs to the value (10.19.3). They panic where the value is borrowed in a way that does not allow it; `try_borrow` and `try_borrow_mut` give `.none` there. |
| [11.12.5] `OnceCell::get(c: &Self): ?&T`, `OnceCell::set(c: &Self, x: T): void!T` | The value, when there is one; set it, or give `x` back when there is one already. |
| [11.12.6] `OnceCell::get_or_init(c: &Self, make: F): &T`, where `F: type(move fn(): T)` | The value, set to what `make` gives when there is none. When `make` sets the cell itself, that value stays and the other is dropped. |

### 11.13 Reading and writing code

[11.13.1] `core::macros` has the types that code is held in while a program is compiled (section 7.10). All of them are `Copy`, and each remembers where it was written, so what is made of it, and what is said about it, is shown there.

| Function | Meaning |
| --- | --- |
| [11.13.2] `Tokens::new(): Self`, `join(a: Self, b: Self): Self`, `is_empty(t: &Self): bool`, `reader(t: Self): Reader` | No tokens; those of `a`, and then those of `b`; whether there are none; and what reads them. |
| [11.13.36] `source(t: Self): &'static str` | The code as text, on one line and without its comments, for a message. |
| [11.13.3] `Name::new(text: &str): Self`, `Name::fresh(text: &str): Self` | A name as if it were written at the call, and one that nothing else has, which starts with `text`. It is an error when `text` is no name. A `Name` has its `text`. |
| [11.13.4] `fail(message: &str): never` | Ends the macro that runs with an error at its call. |

[11.13.5] **A `Text`** has as `raw` what stands between the quotes, with its escapes as they are written. Its methods take bytes of `raw`:

| Method | Meaning |
| --- | --- |
| [11.13.6] `code(t: &Self, from: usize, to: usize): Tokens` | The expression that is written there. |
| [11.13.7] `part(t: &Self, from: usize, to: usize): Tokens` | What is written there, as a string literal of its own. |
| [11.13.8] `shown(t: &Self, code: Tokens, from: usize, to: usize): Tokens` | `code`, with its errors shown at what is written there. |
| [11.13.9] `fail(t: &Self, at: usize, message: &str): never` | Ends the macro with an error at the byte `at`. |

[11.13.10] **A `Reader`** goes through the tokens of a `Tokens`, or of the `tokens` that a `Source` has, from the first. A copy of one goes on from the same place, so trying something and going back is `mut other := r;`.

| Method | Meaning |
| --- | --- |
| [11.13.11] `peek(r: &Self): ?Token`, `next(r: &mut Self): ?Token` | The next token; `next` goes past it. A `Token` has a `text`, its `tokens`, and a `kind`: a `name`, a `keyword`, a `literal`, a `symbol`, or a `group` of brackets with what is inside as a `Source`. Comments are no tokens. |
| [11.13.12] `take(r: &mut Self, text: &str): bool` | Whether the next token is the word or the symbol `text`, which it then goes past. |
| [11.13.13] `group(r: &mut Self, open: &str): ?Source` | The inside of the group that starts with `open`, when that is next. |
| [11.13.14] `name(r: &mut Self): Name` | The name that is next. |
| [11.13.15] `path(r: &mut Self): Tokens`, `expr(r: &mut Self): Tokens`, `pattern(r: &mut Self): Tokens` | The path, the longest expression or type, or the pattern that is next. |
| [11.13.18] `item(r: &mut Self): Item` | The declaration that is next, with what stands above it. |
| [11.13.16] `is_done(r: &Self): bool` | Whether nothing is left. |
| [11.13.17] `fail(r: &Self, message: &str): never` | Ends the macro with an error at the next token. |

Each that reads something particular, as `name`, `expr`, and `item` do, ends the macro with an error at the next token when that is not there.

```
@components { Health: u32, Speed: f32 };

/// A type for each `Name: Value`, which stands for a value of the type `Value`
fn components(source: Source): Tokens {
    mut r := source.reader();
    mut all := Tokens::new();
    while not r.is_done() {
        name := r.name();
        if not r.take(":") { r.fail("expected `:` and a type"); }
        value := r.expr();
        all = all.join(quote { pub struct $name {} impl $name { pub const Value: type = $value; } });
        if not r.take(",") { break; }
    }
    if not r.is_done() { r.fail("expected `,`"); }
    all
}
```

[11.13.19] **An `Item`** is a declaration with all that is written of it, so `quote { $d }` gives the declaration back. Each field can be read and changed:

| Field | What it has |
| --- | --- |
| [11.13.20] `docs: &[&str]` | The lines of its `///`. |
| [11.13.21] `attrs: &[Tokens]`, `user_attrs: &[Tokens]` | Each that is in its `#[…]`, and each that is in its `[[…]]`. |
| [11.13.22] `calls: &[Tokens]` | The `@` calls above it. A macro that stands above a declaration is given none (7.10.5). |
| [11.13.23] `vis: Tokens` | `pub`, `pub(package)`, or nothing. |
| [11.13.24] `kind: ItemKind` | What it declares, which is one of the following. |

| Kind | What it has |
| --- | --- |
| [11.13.25] `fn_item: FnItem` | `name`, `is_unsafe`, `abi`, `generics`, `params`, `ret`, `preds`, and `body`. Each of the `params` is an `ArgItem`, with `user_attrs`, `is_comptime`, a `pattern`, and a `ty`. |
| [11.13.26] `struct_item: StructItem` | `name`, `params`, `preds`, `backing`, `fields`, `is_tuple`, and `blocks`. Each of the `fields` is a `FieldItem`, with `docs`, `user_attrs`, `vis`, a `name`, and a `ty`. Those of a tuple have the names `0`, `1`, and so on. |
| [11.13.27] `union_item: UnionItem` | `name`, `params`, `preds`, `is_raw`, `tag`, `variants`, `is_open`, and `blocks`. Each of the `variants` is a `VariantItem`, with `docs`, `user_attrs`, a `name`, a `payload`, and a `value`. |
| [11.13.28] `trait_item: TraitItem` | `name`, `is_unsafe`, `params`, `supers`, `preds`, and as `items` an `Item` for each thing in it. |
| [11.13.29] `impl_item: ImplItem` | `is_unsafe`, `generics`, the trait as `of`, `self_ty`, `preds`, and `items`. |
| [11.13.30] `const_item: ConstItem`, `static_item: StaticItem` | `name`, `ty`, and `value`, and `params` for a constant. |
| [11.13.31] `other: Tokens` | A `mod`, a `use`, or something of an `extern`, as it is written. |

[11.13.32] A `name` is a `Name`, and every other part is `Tokens`, or a `?Tokens` when it may be left out. `preds` is what is after a `where`, and is empty without one. Each parameter in the `generics` of a function or an impl, and in the `params` of a type or a constant, is a `ParamItem`, with a `name` and a `kind`: `of_type` with each of its bounds, `of_value` with its type, or `of_origin` with what it outlives. `backing` and `tag` are what is in the `(…)` of `struct(u32)` and `union(u8)`, and `blocks` has the block of each `comptime { … }` in a type.

| Function | Meaning |
| --- | --- |
| [11.13.33] `applied(name: Name, params: &[ParamItem]): Tokens` | The type with its own parameters as arguments, as `Pair(A, B)`. |
| [11.13.34] `impl_for(of: Tokens, d: Item, body: Tokens): Tokens` | An impl of the trait `of` for the struct or the union `d`, with `body` in its braces, and the bounds of 6.7.2. |

[11.13.35] **`Code`** is the trait of what a `$` can put in (7.10.7): `trait Code { fn code(x: &Self): Tokens; }`. A type of a program’s own can implement it.

### 11.14 Searching and splitting text

[11.14.1] The trait `base::text::Str` gives these to every `str`, and so to a `String`. A file that calls them names the trait with `use`. None of them allocates, and what gives text gives a part of the text it was asked of, which stays borrowed. An index is one of a byte. What is looked for is a `&str`, also when it is one character.

| Function | Meaning |
| --- | --- |
| [11.14.2] `find(s: &Self, t: &str): ?usize`, `rfind(s: &Self, t: &str): ?usize` | Where `t` starts, at the first place where it is, or at the last. An empty `t` is at the start, or at the end. Either takes a time in proportion to the lengths of both at most. |
| [11.14.3] `contains(s: &Self, t: &str): bool`, `starts_with(s: &Self, t: &str): bool`, `ends_with(s: &Self, t: &str): bool` | Whether `t` is in the text; whether it is at the start, or at the end. |
| [11.14.4] `strip_prefix(s: &Self, t: &str): ?&'s str`, `strip_suffix(s: &Self, t: &str): ?&'s str` | The text without `t` at its start, or at its end, or `.none` when that is not there. |
| [11.14.5] `trim(s: &Self): &str`, `trim_start(s: &Self): &str`, `trim_end(s: &Self): &str` | The text without the white space at both ends, or at one. White space is what Unicode has as `White_Space`. |
| [11.14.6] `split(s: &Self, by: &str): Split('s, 'by)` | An iterator over the parts between one `by` and the next. There is always one more than there are `by`, and any may be empty. An empty `by` panics. |
| [11.14.7] `split_once(s: &Self, by: &str): ?struct { &'s str, &'s str }` | What is before the first `by`, and what is after it. |
| [11.14.8] `lines(s: &Self): Lines('s)`, `words(s: &Self): Words('s)` | Iterators over the lines, without the `\n` or `\r\n` at the end of each, where the last may have none; and over the parts between white space, none of which is empty. |
| [11.14.9] `char_indices(s: &Self): CharIndices('s)` | An iterator over the characters, each after the index at which it starts. |

[11.14.10] `base::text::search` finds bytes in bytes in the same way: `first(s: &[u8], t: &[u8]): ?usize` and `last(s: &[u8], t: &[u8]): ?usize`.

### 11.15 Files, input, and arguments

[11.15.1] `std::fs` has the files of the system. A path is a `&str` with `/` between its parts, on Windows too, and one that does not start at a root is from the folder that the program runs in. A file whose name is not valid Unicode cannot be named.

| Function | Meaning |
| --- | --- |
| [11.15.2] `fs::read(path: &str): List(u8)!IoError`, `fs::read_text(path: &str): String!IoError` | All bytes of a file; its text, where bytes that are not valid UTF-8 are an error of the kind `not_text`. |
| [11.15.3] `fs::write(path: &str, bytes: &[u8]): void!IoError`, `fs::remove(path: &str): void!IoError`, `fs::rename(from: &str, to: &str): void!IoError` | Make `bytes` all that is in a file, which is made when it is not there; remove a file; give a file another path on the same disk, in place of a file that is there. |
| [11.15.4] `File::open(path: &str): File!IoError`, `File::create(path: &str): File!IoError`, `File::append(path: &str): File!IoError` | Open a file to be read; to be written, made or emptied first; or to be written at its end, made first when it is not there. A `File` is closed when it is dropped. |
| [11.15.5] `read(f: &mut Self, into: &mut [u8]): usize!IoError`, `read_rest(f: &mut Self, into: &mut ListIn(u8, A)): void!IoError` | Read some of what comes next, and give how many bytes that is, which is 0 at the end; add all that comes next to a list. |
| [11.15.6] `write(f: &mut Self, bytes: &[u8]): void!IoError`, `seek(f: &mut Self, at: u64): void!IoError`, `size(f: &Self): u64!IoError`, `sync(f: &mut Self): void!IoError` | Write all of `bytes`; go to a byte, counted from the start; how many bytes the file has; wait until what was written is on the disk. |

[11.15.7] **Small writes.** Each call of a `File` asks the system. `Writer::new(file: File): Writer` collects what is written, and gives it to the system 16 KiB at a time. It implements `Write`, so `write(&mut out, value)` shows a value in the file, and it has `write(w: &mut Self, bytes: &[u8]): void!IoError` and `flush(w: &mut Self): void!IoError` too. After an error it writes nothing more, and `finish(w: Self): void!IoError`, which writes what is left and closes the file, gives the first one. So one look at the end is enough. A `Writer` that is dropped without `finish` writes what is left, and an error of that is lost.

[11.15.8] **Errors.** `std::IoError` has a `kind: IoErrorKind`, which is the same on every system, and a `code: i32`, which is the system’s own number, or 0 when it was not the system that found the error. The kinds are `not_found`, `no_access`, `exists`, `not_empty`, `not_text`, `bad_path`, `no_space`, and `other`. A folder where a file is wanted is `no_access`. The error does not say which path it was for.

[11.15.9] **Arguments.** `std::args(): &'static [&'static str]` gives what the program was started with: its own name first, and then each argument. The first call makes the list, which stays until the program ends. An argument that is not valid Unicode panics. The list is empty in a program with a start function of its own (14.5.3).

[11.15.10] **What is in a folder.** `fs::list(path: &str): List(Entry)!IoError` gives all that is in the folder at `path`, but not what is in the folders there, in the order of the names. An `Entry` has a `name: String`, without the path of the folder, and a `kind: Kind`, which is `file`, `folder`, `link` for another path that the system goes on with, or `other`. A part of a name that is not valid Unicode is shown as `\u{FFFD}`, and nothing can be opened by such a name.

| Function | Meaning |
| --- | --- |
| [11.15.11] `fs::info(path: &str): Info!IoError` | What is at a path: its `kind: Kind`, and its `size: u64` in bytes, which is 0 for all but a file. It follows links. When nothing is there, that is an error of the kind `not_found`. |
| [11.15.12] `fs::create_folder(path: &str): void!IoError` | Make a folder, and each folder above it that is not there. It is no error when the folder is there already. |
| [11.15.13] `fs::remove_folder(path: &str): void!IoError` | Remove a folder that is empty. Otherwise it is an error of the kind `not_empty`. |

[11.15.14] **Line by line.** `Reader::new(file: File): Reader` reads a file 16 KiB at a time, and `Reader::input(): Reader` does so with the standard input: what the user types, or what another program gives this one. `line(r: &mut Self, into: &mut String): bool!IoError` makes `into` the next line, without the `\n` or `\r\n` at its end, and gives `false` when there is none. The last line needs no `\n`. A line that is not valid UTF-8 is an error of the kind `not_text`, and the next call gives the line after it. `read(r: &mut Self, into: &mut [u8]): usize!IoError` gives some of what comes next, as for a `File`.

```
use std::{String, fs::Reader, print, println};

fn talk(): void!std::IoError {
    mut input := Reader::input();
    mut line := String::new();
    print("> ");
    while try input.line(&mut line) {
        println(@fmt("you said {line}"));
        print("> ");
    }
}
```

[11.15.15] A `Reader` is ahead of what it has given out. So a program makes one for its input and keeps it: a second one misses what the first has read.

### 11.16 Shaders

[11.16.1] The library `gpu` is for the shaders of section 14.9. It needs only `core`, and it has nothing of how a program runs a shader.

| Item | Meaning |
| --- | --- |
| [11.16.2] `compute(comptime f: fn(Args, Id): V, comptime group: [u32; D])` | The shader that runs `f` once for each thread, in groups of this size. `Id` is a `ThreadId`, a `ThreadId2`, or a `ThreadId3`, and `D` is how many dimensions that has. It is a `Compute(Args)` when `V` is `void`, and else a `Phase`. |
| [11.16.3] `Phase(Args, V, Id, N, P)` | The first `P` phases of a shader, of which the last gives a `V` for each of the `N` threads of a group. `then(p: Self, comptime f: fn(Args, &[V; N], Id): W)` adds `f` as the next one, and is a `Compute(Args)` or a `Phase` as for `compute`. `reduce(p: Self, comptime by: fn(&Values(V, N)): R, comptime f: fn(Args, R, Id): W)` does so, too, and gives `f` what `by` makes of the values (14.9.30). |
| [11.16.21] `Values(V, N)` | What the `N` threads of a group gave, for `reduce`. `sum(v: &Self, of: F): T`, `min`, and `max` take `of(v)` for each value `v`, with `T: type(Lane)`, an integer or a float, and `F: type(fn(&V): T)`. `any(v: &Self, test: F): bool` and `all` say whether `test` is true for one of them, or for each. They may call it for all of them. |
| [11.16.4] `compute_shared(comptime phases: [fn(Args, Id, &S); P], comptime group: [u32; D]): Compute(Args)` | The shader whose threads run these phases, one after another, and share an `S` with those of their group. |
| [11.16.5] `unsafe compute_unchecked`, `unsafe compute_shared_unchecked` | The same without checks in a release build, as 14.9.24 says. That holds for each phase that `then` adds, too. |
| [11.16.6] `Compute(Args)` | A compute shader: its `code: &'static [u32]`, with the entry point `main`, and its `group: [u32; 3]`. In a debug build, `debug_code: ?&'static [u32]` is the same for a GPU that has `VK_KHR_shader_abort`, which reports a check that fails (14.9.23). In a release build, it is `.none`. `groups_for(c: &Self, threads: [u32; N]): [u32; N]` gives how many groups have at least so many threads in each dimension. |
| [11.16.7] `ThreadId`, `ThreadId2`, `ThreadId3` | Which thread runs: its number among all, in `x`, `y`, and `z`, that of its group, in `group`, and its place in the group, in `local`. The last two also have that place as one number, `index`. `first_in_group(id: Self): ?GroupId` is the id of the group for its first thread, and `.none` for all others. |
| [11.16.8] `GroupId` | Which group runs: its number among all, in `x`. |
| [11.16.9] `Ptr(T)` | The address of a `T` that any thread may read. `unsafe new(address: u64 is 1..): Self` makes one, `address(p: Self): u64 is 1..` gives its number, and `unsafe offset(p: Self, n: i32): Self` is the one that is `n` values further. In a shader, it implements `Deref`. |
| [11.16.10] `PtrMut(T)` | The address of a `T` that a shader may write, with the same three functions, `unsafe write(p: Self, x: T)`, and `unsafe as_mut(p: &mut Self): &mut T`. |
| [11.16.11] `Slice(T)` | Values one after another that any thread may read. `unsafe new(data: Ptr(T), len: u32): Self` makes one, and `empty(): Self` one without values. In a shader, it is used as a `[T]`. |
| [11.16.12] `SliceMut(T)` | Values one after another, of which each thread may use the one with its number, as in `output[id]`. `unsafe new(data: PtrMut(T), len: u32): Self` and `empty(): Self` make one. |
| [11.16.13] `GroupSliceMut(T)` | Values one after another, of which the first thread of each group may use the one with the number of the group, as in `sums[group]`. It has the same functions as `SliceMut`. |
| [11.16.19] `ShaderTrap` | What a check that failed in a shader says: `info`, a `core::trap::TrapInfo` whose message is as it is written, and `thread: [u32; 3]`, the position of the thread among all. It is shown with the values in the message, as `game.hxl:7:21: item 12 is 205, in thread (12, 0, 0)`. |
| [11.16.20] `trap_in(report: &[u8]): ?ShaderTrap` | The check that failed first, as the bytes say that Vulkan gives once the device is lost: the `pMessageData` of a `VkDeviceFaultShaderAbortMessageInfoKHR`. It is `.none` when no shader of Hexlang wrote them. |

[11.16.14] **`core::spirv`** has what such a library is made of (14.9.26). Stages, modes, storage classes, and decorations are numbers of the SPIR-V specification, in the structs `Stage`, `Mode`, `Storage`, and `Decoration`, and those that `gpu` uses have names, as `Stage::COMPUTE`.

| Item | Meaning |
| --- | --- |
| [11.16.15] `Entry`, `unsafe compile(entries: [Entry; N], checks: bool): &'static [u32]` | An entry point, with its `name`, `stage`, `modes`, and `phases: &'static [fn()]`, the functions that each thread runs in turn; the SPIR-V of a shader with these. `unsafe compile_debug(entries: [Entry; N]): ?&'static [u32]` is the one that reports, and `.none` in a release build. Between two phases, the threads of a group wait for each other, and see what the others wrote. |
| [11.16.22] `wave(comptime how: Wave, x: T): T`, `leave(): never`, `has_checks(): bool` | One number of the `x` of each thread of the wave that reaches the call: `.sum`, which wraps, `.before`, the sum of those before this thread, `.min`, or `.max`. Of `bool`s, `.min` says whether all are true, and `.max` whether any is. `leave` ends the thread as a check that fails does, and reports nothing. `has_checks` says whether the shader has the checks of the language. |
| [11.16.23] `math(comptime number: u32, x: f32): f32`, `math_of_two(comptime number: u32, x: f32, y: f32): f32` | What the function of the GPU gives that has this number in the instruction set `GLSL.std.450`, as 13 for the sine, and 26 for `x` to the power of `y`. |
| [11.16.16] `variable(comptime name: &'static str, comptime storage: Storage, comptime decorations: &'static [Decoration]): *mut T` | The variable of that name, one for all calls with the same arguments. So far, it may be of the classes `INPUT`, `WORKGROUP`, `PRIVATE`, and `PUSH_CONSTANT`, and of 3, which is the output. One of `WORKGROUP` starts with 0 in each number, but for what is in an `Uninit`. |
| [11.16.17] `Vector(T, N)` | `N` numbers in `lanes: [T; N]` that SPIR-V has as one vector, as most values of the GPU are. |
| [11.16.18] `unsafe at(address: u64): *mut T` | A pointer to what is at this address in memory of the GPU. |

### 11.17 Mathematics for graphics

[11.17.1] The library `math` needs only `core`, and everything in it works on a CPU, in a shader, and at compile time. Angles are in radians, `radians(degrees)` and `degrees(radians)` convert them, and `PI` and `TAU` are half a turn and a whole one.

[11.17.2] **Functions.** `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2(y, x)`, `exp`, `exp2`, `ln`, `log2`, and `pow(x, y)` take `f32` and give it, and `sin_cos(x)` gives both at once. On a CPU, the result is the nearest `f32`, or in rare cases the one beside it, the same on every processor. In a shader, each is the GPU’s own, which is faster and less exact: `asin` and `acos` are right to three digits there, and `pow` has no result for an `x` below 0.

| Item | Meaning |
| --- | --- |
| [11.17.3] `Vec2`, `Vec3`, `Vec4` | Two, three, and four `f32` in the fields `x`, `y`, `z`, and `w`, one after another with nothing between, aligned as an `f32`. |
| [11.17.4] `IVec2`, `IVec3`, `IVec4`, `UVec2`, `UVec3`, `UVec4` | The same of `i32` and of `u32`, whose arithmetic is checked as that of numbers is. |
| [11.17.5] `+`, `-`, `*`, `/` | Each field with that of another vector, or with one number, which is at the right: `v * 2.0`. Unary `-` is for all but the unsigned ones. |
| [11.17.6] `new(x, y, …)`, `splat(number)`, `ZERO`, `ONE`, `X`, `Y`, `Z`, `W` | A vector with these fields, one with this number in each, and constants, where `X` has 1 in `x` and 0 elsewhere. |
| [11.17.7] `dot(a, b)`, `min(a, b)`, `max(a, b)`, `clamp(a, low, high)`, `abs(a)` | For every vector, but for `abs` of unsigned ones. Where a field of `a` or `b` is NaN, `min` and `max` give that of `a`. |
| [11.17.8] `length(a)`, `normalize(a)`, `lerp(a, b, t)`, `floor(a)` | For vectors of `f32`. `normalize` gives NaN for `ZERO`, which has no direction. `lerp` is `a` where `t` is 0, and `b` where it is 1. |
| [11.17.9] `as_vec3(v)`, `as_ivec3(v)`, `as_uvec3(v)`, and the same with 2 and 4 | The vector with each field converted as `as` does it (9.5.2). |
| [11.17.10] `Vec3`: `cross(a, b)`, `extend(v, w)`; `Vec4`: `truncate(v)` | `X.cross(Y)` is `Z`. `extend` adds a `w`, and `truncate` takes it away. |
| [11.17.11] `lanes(v): simd(T, 4)`, `from_lanes(v)` | A vector of four as one register, and back. |
| [11.17.12] `Mat3`, `Mat4` | Three and four columns, in the fields `x` to `w`. `a * b * v` is what `a` makes of what `b` makes of `v`. Both have `IDENTITY`, `transpose`, and `inverse`, and `Mat3` has `determinant`. The inverse of a matrix that can’t be undone has infinities and NaN. |
| [11.17.13] `Mat4`: `from_translation(by)`, `from_scale(by)`, `from_quat(q)`, `from_mat3(m)`, `from_scale_rotation_translation(scale, rotation, translation)` | What moves, scales, and turns. The last does all three in that order, and is faster than a product. |
| [11.17.14] `Mat4`: `look_at(eye, target, up)` | The space as a camera at `eye` has it that looks at `target`: `x` is to the right, `y` is up, and what is in front has a `z` below 0. |
| [11.17.15] `Mat4`: `perspective(fov_y, aspect, near)`, `orthographic(low, high)` | What shows that space on a screen of Vulkan. The depth is 1 where it is the nearest and comes to 0 far away, so depth is cleared to 0, and the greater one is in front. `perspective` has no end. |
| [11.17.16] `Quat` | A rotation as a quaternion of length 1. `a * b` turns as `b` does and then as `a` does, and `q * v` is the `Vec3` `v` turned. It has `IDENTITY`, `from_axis_angle(axis, angle)`, `from_mat3(m)`, `to_mat3(q)`, `inverse(q)`, `normalize(q)`, and `slerp(a, b, t)`, which turns the shortest way from `a` to `b`. |
| [11.17.17] `WideVec2(N)`, `WideVec3(N)`, `WideVec4(N)` | `N` vectors, whose fields are each a `simd(f32, N)`, for the loops of a CPU over many of them. They have the operators and methods of 11.17.5, 11.17.7, 11.17.8, and `cross`, where a number is a `simd(f32, N)` with one for each vector. `splat(v)` has `v` in each place, `from_array([…])` and `to_array(v)` convert an array of vectors, and `select(mask, yes, no)` takes each from `yes` where the `Mask(f32, N)` is true, and else from `no`. |

```
use math::{Mat4, Quat, Vec3};

fn place(at: Vec3, angle: f32): Mat4 {
    Mat4::from_translation(at) * Mat4::from_quat(Quat::from_axis_angle(Vec3::Y, angle))
}
```
